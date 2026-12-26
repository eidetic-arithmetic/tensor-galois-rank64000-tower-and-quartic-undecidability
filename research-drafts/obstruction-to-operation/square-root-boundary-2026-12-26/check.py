"""Exact finite checks for Obstruction-to-Operation.tex. Python 3 + SymPy."""
from itertools import combinations, combinations_with_replacement, product
from fractions import Fraction as Q
import sympy as s

x, y, z, w, h = s.symbols("x y z w h")


def D(p, X):
    a, b, c = X
    return a**3 + p*b**3 + p*p*c**3 - 3*p*a*b*c


def readings(C, variables, expected):
    # No defining polynomial, field, roots or reciprocal relations supplied.
    letters = variables[1:]
    partials = [s.diff(C, u).subs(x, 1) for u in variables]
    G = s.groebner(partials, *letters, order="grevlex", domain=s.QQ)

    def reduce_word(f):
        return G.reduce(s.sympify(f))[1]

    words = [s.prod(t) for k in range(3)
             for t in combinations_with_replacement(letters, k)]
    # Use standard monomials only, including 1.
    basis = [t for t in words if reduce_word(t) == t]
    assert len(basis) == expected and G.is_zero_dimensional

    def column(f):
        r = s.Poly(reduce_word(f), *letters)
        v = s.Matrix([r.coeff_monomial(t) for t in basis])
        assert s.expand(r.as_expr() - sum(a*b for a, b in zip(v, basis))) == 0
        return v

    mats = [s.Matrix.hstack(*(column(a*b) for b in basis)) for a in basis]
    for a, A in zip(basis, mats):
        for b, B in zip(basis, mats):
            assert A*B == B*A
            assert A*B == sum((c*M for c, M in zip(column(a*b), mats)),
                              s.zeros(expected))
    # A full-degree irreducible generator also certifies field, rather than
    # a quotient with additional invisible components.
    generator = sum(mats[1:len(variables)], s.zeros(expected))
    assert generator.charpoly().as_poly().is_irreducible
    first = [s.Integer(1), *letters]
    n = len(first)
    constraints = s.Matrix.vstack(*(s.Matrix.hstack(
        *(column(a*b)[n:, :] for a in first)) for b in first))
    dim = n - constraints.rank()
    assert dim == (3 if n == 3 else 1)
    print("gradient quotient:", n, "readings, basis", basis,
          "quadratic kernel", len(words)-expected, "operator dimension", dim)
    return mats


A = readings(D(2, (x, y, z)), (x, y, z), 3)
assert A[1]**2 == A[2] and A[1]*A[2] == s.eye(3)/2
C = D(2, (x, y, z)) + D(3, (x, w, h))
readings(C, (x, y, z, w, h), 9)
p = s.Symbol('p', nonzero=True)
b1 = 1-p*y*z
assert s.expand(b1**2-b1-p**2*(z**2*(y**2-z)+z*(z**2-y/p))) == 0
assert s.expand(y*b1+p*(z*(y**2-z)+z**2-y/p)) == 0

# Static identity / Boolean witness. Invert the subset sums independently.
for a in range(2, 11):
    b = [Q(1, a)] + [Q(i & 1, i.bit_count()) for i in range(1, 1 << a)]
    for i in range(a):
        for mask in range(1 << a):
            if mask & (1 << i):
                b[mask] -= b[mask ^ (1 << i)]
    assert b[-1] == 0 and b[-2] != 0
    assert max(mask.bit_count() for mask, v in enumerate(b) if v) == a-1
    for mask in range(1, 1 << a):
        t = mask.bit_count()
        assert b[mask] == (-1)**t*(Q(1, a)-Q(mask & 1, t))
print("static proof degrees 4,6,...,20 and square identity checked")


def unit_action(p):
    # Recover a generator a from y=1/a, then solve multiplication on 1,a,a^2.
    inv = s.groebner([y**2-z, p*z**2-y, p*y*z-1, w*y-1], y, z, w,
                     order="lex", domain=s.QQ)
    relation = inv.polys[-1].as_expr()
    assert relation == w**3-p
    for total in range(1, 100):
        for a in range(total+1):
            for b in range(total-a+1):
                c = total-a-b
                if (a, b, c) == (1, 0, 0) or D(p, (a, b, c)) != 1:
                    continue
                def col(i):
                    r = s.rem((a+b*w+c*w**2)*w**i, relation, w)
                    return s.Matrix([r.coeff(w, j) for j in range(3)])
                M = s.Matrix.hstack(*(col(i) for i in range(3)))
                assert M.det() == 1
                X = s.Matrix([x, y, z])
                assert s.expand(D(p, M*X)-D(p, X)) == 0
                print("unit from coefficient enumeration:", p, (a, b, c))
                return M
    raise AssertionError("no unit")


T, S = map(unit_action, (2, 3))
assert T[:, 0] == s.Matrix([1, 1, 1]) and S[:, 0] == s.Matrix([4, 3, 2])
assert T.inv() == s.Matrix([[-1, 0, 2], [1, -1, 0], [0, 1, -1]])
assert min(sum(T[:, j]) for j in range(3)) == 3

# Coupled nine-variable example; no use of floating point or analytic limits.
X = [s.Matrix(s.symbols("a%d b%d c%d" % (i, i, i))) for i in range(3)]


def coupled(Y):
    single = sum(D(2, v) for v in Y)
    pairs = sum(D(2, u+v) for u, v in combinations(Y, 2))
    return single + (D(2, sum(Y, s.zeros(3, 1)))-pairs+single)*s.Rational(1, 2)


assert s.expand(coupled([T*v for v in X])-coupled(X)) == 0
power = T**61
assert (power-s.eye(3)).applyfunc(lambda i: i % 13) == s.zeros(3)
v = power[:, 0]
a, b, c = v
assert 79*a < 100*b < 80*a and 62*a < 100*c < 64*a
assert coupled([v]*3) == 6
# Recover the singular flat by computing the kernel at the diagonal point.
F = coupled(X)
V = [j for block in X for j in block]
def at_point(f):
    return s.rem(s.expand(4*f.subs(dict(zip(V, [1, w**2/2, w/2]*3)))),
                 w**3-2, w)
assert all(at_point(s.diff(F, j)) == 0 for j in V)
H = s.hessian(F, V).applyfunc(at_point)
for k in range(3):
    d = s.zeros(9, 1)
    d[3*k:3*k+3, 0] = s.Matrix([1, w**2/2, w/2])
    assert all(s.rem(f, w**3-2, w) == 0 for f in H*d)
normal = H.extract([1, 2, 4, 5, 7, 8], [1, 2, 4, 5, 7, 8])
assert s.rem(normal.det(method="berkowitz"), w**3-2, w) != 0
print("coupled cubic: gradient, normal rank 6, invariance, mod 13, minimum witness")

# Rational enclosures for the positive real roots and hence both ratio moves.
def root_interval(p):
    a, b = Q(1), Q(2)
    for _ in range(60):
        m = (a+b)/2
        if m**3 < p:
            a = m
        else:
            b = m
    assert a**3 < p < b**3
    return a, b


def emb(M, t):
    return sum(Q(int(v))*t**i for i, v in enumerate(M[:, 0]))


def check_ratios(p, lo, hi):
    for k, l, r in ((1, *lo), (2, *hi)):
        a, b = root_interval(p)
        assert Q(l, 100)+Q(1, 1000) < 1/b**k < 1/a**k < Q(r, 100)-Q(1, 1000)


check_ratios(2, (78, 81), (61, 65))
check_ratios(3, (68, 71), (47, 50))
u0, u1 = (emb(T, r) for r in root_interval(2))
v0, v1 = (emb(S, r) for r in root_interval(3))
assert 4**13 > 13**7
assert 3 < u0 < u1 < 4 and 12 < v0 < v1 < 13
eps = Q(1, 10000)
found = {}
for i, j in product(range(1, 15), range(1, 9)):
    lo, hi = u0**i/v1**j, u1**i/v0**j
    if Q(11, 10) < lo < hi < Q(6, 5):
        found.setdefault("+", (i, j))
    if Q(4, 5) < lo < hi < Q(9, 10):
        found.setdefault("-", (i, j))
assert found == {"+": (2, 1), "-": (13, 7)}
for l, r in ((Q(11, 10), Q(6, 5)*Q(3, 2)), (Q(4, 5)*Q(3, 2), Q(9, 10)*2)):
    assert 1 < l*(1-eps)/(1+eps) < r*(1+eps)/(1-eps) < 2
print("two inverse moves:", found, "with strict rational margins")

# Weak test ambiguity and repair; original shear calculation.
for delta in (1, 2):
    M = s.Matrix([[x, delta*y], [y, x]])
    assert M[:, 0] == s.Matrix([x, y])
    assert (M*s.Matrix([1, 1]))[0]-(M*s.Matrix([1, 1]))[1] == (delta-1)*y
L = s.Matrix(2, 3, s.symbols("l:6"))
lx, ly = L*s.Matrix([x, y, z])
rows = s.Poly(2*y*ly-z*lx, x, y, z).coeffs()
kernel = s.linear_eq_to_matrix(rows, list(L))[0].nullspace()
assert kernel == [s.Matrix([0, 2, 0, 0, 0, 1])]
assert s.expand((y+w*z)**2-z*(x+2*w*y+w*w*z)-(y*y-x*z)) == 0
print("marked alternatives and primitive unipotent shear checked")

# Sections 10--12. Independent checks of the rank criterion on coordinate
# arrangements. The physical field data were recovered above.
def arrangement(sites, n):
    h = len(sites)
    k = len(sites[0])
    assert all(len(site) == k for site in sites)
    assert not set.intersection(*sites)
    supports = [frozenset(i for i, site in enumerate(sites) if j in site)
                for j in range(n)]
    layers = {}
    for I in supports:
        layers.setdefault(len(I), []).append(I)
    for l, terms in layers.items():
        assert all(sum(i in I for I in terms)*h == l*len(terms)
                   for i in range(h))
    slots = [I for I in set(supports) if 3*len(I) == h]
    D = {I: set.intersection(*(sites[i] for i in I)) for I in slots}
    passed = (sum(map(len, D.values())) == n and
              set().union(*D.values()) == set(range(n)) and
              all(set().union(*(D[I] for I in slots if i in I)) == site
                  for i, site in enumerate(sites)))
    return passed, supports


# Three complementary k-planes, as in the coupled example.
assert arrangement([set(range(i, 9, 3)) for i in range(3)], 9)[0]
# Orthogonal pairs of lines in the F_3^2 grid and all four directions.
for blocks in (2, 4):
    sites = [{3*j+t for j, t in enumerate((i, k, (i+k)%3, (i-k)%3)[:blocks])}
             for i, k in product(range(3), repeat=2)]
    passed, supports = arrangement(sites, 3*blocks)
    assert passed and len(set(map(frozenset, sites))) == 9
    assert any(sites[0] & other for other in sites[1:])
    # Every block norm is invariant, checked at the level of all site weights.
    for j in range(blocks):
        for i in range(9):
            assert sum(3*(i in I)-1 for I in supports[3*j:3*j+3]) == 0
    if blocks == 4:
        assert all(len(a & b) == 1 for a, b in combinations(sites, 2))
# Extra normal coordinates rule out a frame by the strict layer inequality.
assert not arrangement([{i} for i in range(3)], 4)[0]
print("site ranks: complementary triple, two grids, strict normal defect checked")

# Common-word construction on a full independent tuple in the two-field cone.
# Each of these six marked points has score 2. Invertible common updates keep
# that exact score, even while the directions move.
def inside(point):
    a, b, c, d, e, f = point
    return (1 <= a <= d <= 2*a and 78*a <= 100*b <= 81*a
            and 61*a <= 100*c <= 65*a and 68*d <= 100*e <= 71*d
            and 47*d <= 100*f <= 50*d)


def score(point):
    return D(2, point[:3])+D(3, point[3:])


# A rationally independent tuple from arbitrary high bands is not needed
# for this test. Pick a small full-rank positive tuple, then drive all six.
def seed():
    one = s.Matrix([1, 0, 0])
    choices = []
    for i, j in product(range(1, 140), range(1, 74)):
        a, b = T**i*one, S**j*one
        if 11*a[0] < 10*b[0] < 18*a[0] and inside(a.col_join(b)):
            choices.append(a.col_join(b))
            if len(choices) >= 6:
                A = s.Matrix.hstack(*choices)
                if A.rank() == 6:
                    return A[:, list(A.rref()[1])]
    raise AssertionError("no seed tuple")


X0 = seed()
assert X0.det() != 0
# Use a tighter pair of return increments to preserve all six margins.
R = [(i, j) for i in range(1, 401) for j in range(1, 220)
     if abs(i*135-j*252) < 220]
def choose_increment(positive):
    for i, j in R:
        l, r = u0**i/v1**j, u1**i/v0**j
        if (1 < l < r < Q(103, 100) if positive else Q(97, 100) < l < r < 1):
            return s.diag(T**i, S**j)
    raise AssertionError("no increment")


grow, shrink = choose_increment(True), choose_increment(False)
X1 = X0
for _ in range(16):
    X1 = (grow if X1[0, 0]*X0[3, 0] <= X0[0, 0]*X1[3, 0] else shrink)*X1
    for j in range(6):
        assert inside(X1[:, j]) and score(X1[:, j]) == 2
print("common switches: six independent score-two points, 16 exact steps")

# Sections 13--16. On a coordinate arrangement the maximal excess is
# attained on a coordinate space (take pivots in a fixed flag).
def largest_coordinate_maximizer(n, sites):
    def degree(W):
        return 3*sum(len(W & S) for S in sites)-len(sites)*len(W)
    spaces = [{i for i in range(n) if mask >> i & 1} for mask in range(1 << n)]
    best = max(map(degree, spaces))
    ans = set.union(*(W for W in spaces if degree(W) == best))
    assert degree(ans) == best
    return ans


assert largest_coordinate_maximizer(5, [{i} for i in range(3)]) == set(range(3))
joint = [{i, 3+j} for i, j in product(range(3), range(5))]
assert largest_coordinate_maximizer(8, joint) == set(range(3))
assert largest_coordinate_maximizer(5, [{i} for i in range(5)]) == set()
print("fixed spaces: added normals, cubic plus quintic, pure quintic")

# Verify the metric compression identity after a nonorthogonal marking.
B = s.Matrix([[1, 2, 0], [0, 1, -1], [1, 0, 1]])
P = [B*s.eye(3)[:, i]*B.inv()[i, :] for i in range(3)]
G = B.inv().T*B.inv()
assert sum(P, s.zeros(3)) == s.eye(3)
kernel_forms = [B.inv().T*s.hessian(x*y*z, (x, y, z)).diff(t)*B.inv()
     for t in (x, y, z)]
for i, proj in enumerate(P):
    assert proj.T*G == G*proj
    for j, form in enumerate(kernel_forms):
        assert proj.T*form+form*proj == int(i != j)*form
    assert kernel_forms[i].rank() == 2 and kernel_forms[i]*proj == s.zeros(3)
# Simultaneous reading and fibre action with three reciprocal weights.
scale = B*s.diag(2, 3, s.Rational(1, 6))*B.inv()
for q, a in zip(kernel_forms, (2, 3, s.Rational(1, 6))):
    assert scale.T*(a*q)*scale == q
print("quadratic compression, three kernels and simultaneous response transport")

# A fourth projective singularity is impossible on a nonzero ternary
# cubic already singular on the three axes.
mon = [s.prod(t) for t in combinations_with_replacement((x, y, z), 3)]
grad = s.Matrix(mon).jacobian([x, y, z])
system = s.Matrix.vstack(*(grad.T.subs(dict(zip((x, y, z), v)))
                           for v in s.eye(3).tolist()))
assert system.rank() == 9
assert s.Matrix(mon).dot(system.nullspace()[0]) == x*y*z
print("three-axis ternary cubic restriction: rank 9 of 10")

# Section 17. Solve (21) after deliberately spoiling each complement.
# The columns of the comparison matrix come only from the mixed cubic.
def find_shear(linear, error, normal):
    cols = [s.Poly(f*v, *normal) for f in linear for v in normal]
    target = s.Poly(error, *normal)
    rows = sorted(set().union(*(p.monoms() for p in cols+[target])))
    lhs = s.Matrix([[p.coeff_monomial(m) for p in cols] for m in rows])
    rhs = s.Matrix([target.coeff_monomial(m) for m in rows])
    solution, free = lhs.gauss_jordan_solve(rhs)
    assert not free.rows and lhs*solution == rhs
    return solution.reshape(len(linear), len(normal))


assert find_shear([y*z], (2*y-3*z)*y*z, [y, z]) == s.Matrix([[2, -3]])
# Work in splitting coordinates of four norm blocks. Every pair of sites
# overlaps. Test recovery in different nonorthogonal charts at all nine.
projs = []
nrm = s.Matrix(s.symbols("n:8"))
for r, site in enumerate(sites):
    ax = sorted(site)
    off = sorted(set(range(12))-site)
    inj, comp = s.eye(12)[:, ax], s.eye(12)[:, off]
    mix = s.Matrix(4, 8, lambda i, j: (r+3*i+5*j+i*j) % 7-3)
    bad_basis = inj.row_join(comp+inj*mix)
    # Evaluate the original cubic on the transverse columns.
    val = (comp+inj*mix)*nrm
    cubic = sum(s.prod(val[3*i:3*i+3, 0]) for i in range(4))
    mixed = [nrm[2*i]*nrm[2*i+1] for i in range(4)]
    assert s.expand(cubic) != 0
    solved = find_shear(mixed, cubic, list(nrm))
    proj = inj*s.eye(4).row_join(solved)*bad_basis.inv()
    assert proj == inj*inj.T
    projs.append(proj)
assert all(a*b == b*a for a, b in combinations(projs, 2))
assert sum(projs, s.zeros(12)) == 3*s.eye(12)
print("shear repair: 9 nonzero errors, 32 recovered coefficients each, 36 commuting pairs")

# Determinant counterexample. For any three roots the Vandermonde product
# is nonzero. Check one single-site scaling which moves a fourth site.
t = s.Symbol("t")
assert s.Poly(t**4-2).is_irreducible
a, b, c = s.symbols("a b c")
col = lambda r: s.Matrix([1, r, r*r])
assert s.expand(col(a).row_join(col(b)).row_join(col(c)).det()
                - (b-a)*(c-a)*(c-b)) == 0
H = s.eye(3)*s.Rational(1, 2)+s.Rational(7, 2)*col(t)*s.Matrix([[1, 0, 0]])
assert H.det() == 1 and H*col(t) == 4*col(t)
assert (H*col(-t)).row_join(col(-t)).extract([0, 1], [0, 1]).det() != 0
print("moving singular component: determinant preserved while a second site moves")

# §§20–28. All rotation comparisons use rational enclosures.
# Certify that the units used are fundamental in the coefficient orders.
# For 1 < E < 13, every coefficient has absolute value < (13+2)/3.
for prime, matrix in [(2, T), (3, S)]:
    lo, hi = root_interval(prime)
    for vec in product(range(-5, 6), repeat=3):
        if D(prime, vec) != 1 or vec in [(1, 0, 0), tuple(matrix[:, 0])]:
            continue
        low = sum(c*(lo if c > 0 else hi)**i for i, c in enumerate(vec))
        high = sum(c*(hi if c > 0 else lo)**i for i, c in enumerate(vec))
        assert high < 1 or low > emb(matrix, hi)
    variables = s.Matrix(s.symbols('f0:3'))
    assert s.expand(s.hessian(D(prime, variables), list(variables)).det()
                    + 54*prime**2*D(prime, variables)) == 0
print("fundamental positive units verified in both orders, Hessian factors verified")

# log by positive atanh series with explicit geometric remainder
def log_interval(x):
    z = (x-1)/(x+1)
    assert 0 < z < 1
    y = 2*sum(z**(2*j+1)/(2*j+1) for j in range(18))
    return y, y+2*z**37/(37*(1-z*z))

al = log_interval(u0**2/v1)[0]
ah = log_interval(u1**2/v0)[1]
bl = log_interval(v0**7/u1**13)[0]
bh = log_interval(v1**7/u0**13)[1]
slope_lo, slope_hi = al/(al+bh), ah/(ah+bl)
scale = 10**12
low = int(scale*slope_lo)
high = int(scale*slope_hi)+1
def wraps(n):
    assert n*low//scale == n*high//scale
    return n*low//scale
word = bytes(wraps(i+1)-wraps(i) for i in range(5000))
for length in range(1, 81):
    assert len({word[i:i+length] for i in range(len(word)-length+1)}) == length+1
print("rotation: 5000 certified letters, n+1 factors through n=80")

# Exact periods at prime powers by direct orbit enumeration.
def step(block, prime):
    a, b, c = block
    if prime == 2:
        return a+2*b+2*c, a+b+2*c, a+b+c
    return 4*a+6*b+9*c, 3*a+4*b+6*c, 2*a+3*b+4*c

def period(block, q):
    v = (1, 0, 0)
    for j in range(1, 100000):
        v = tuple(c % q for c in step(v, block))
        if v == (1, 0, 0):
            return j
    raise AssertionError("period bound")

for p in [2, 3, 5]:
    orders = [(period(2, p**a), period(3, p**a)) for a in range(1, 6)]
    assert all(tuple(p*c for c in x) == y for x, y in zip(orders[2:], orders[3:]))
    print("period pairs at powers 1..5 of", p, orders)

# Enumerate the entire window up to the last first hit for small moduli.
# Both positive powers have strictly increasing first entries after step one.
def visits():
    u = v = (1, 0, 0)
    j = 0
    for i in range(1, 50001):
        u = step(u, 2)
        while v[0] < u[0]:
            j += 1
            v = step(v, 3)
        if inside(u+v):
            yield i, j, u+v

for q in [2, 4, 8, 16]:
    P, R = period(2, q), period(3, q)
    seen = {}
    first = None
    replay = None
    completed = None
    for i, j, point in visits():
        key = (i % P, j % R)
        residue = tuple(c % q for c in point)
        assert seen.setdefault(key, residue) == residue
        if first is None:
            first = key
        elif first == key and replay is None:
            replay = i
        if len(seen) == P*R and completed is None:
            completed = i
        if completed is not None and replay is not None:
            break
    assert len(set(seen.values())) == P*R and replay is not None
    print("q, records, first replay index, completion index:", q, P*R, replay, completed)

# §§31–32. The marked evaluation gives every centered coordinate.
# A character orbit of size h on coordinate powers, restricted to
# the rational hyperplane sum X_i=0, has one negative-weight basis.
from itertools import permutations
from math import comb

for size in range(2, 10):
    reads = size*s.eye(size)-s.ones(size)
    assert reads.rank() == size-1 and reads*s.ones(size, 1) == s.zeros(size, 1)
    weight = [size-1]+[-1]*(size-1)
    restriction = s.eye(size-1).col_join(-s.ones(1, size-1))
    costs = []
    for omitted in range(size):
        basis = [i for i in range(size) if i != omitted]
        assert abs(restriction[basis, :].det()) == 1
        costs.append(sum(weight[i] for i in basis))
    assert min(costs) == 1-size and sum(costs) == 0
print("marked clock and negative exchange bases through nine positions")

# §33. Collect before reading a leading term, using xyz=1.
def norm_one_terms(expr):
    data = {}
    for (i, j, k), coeff in s.Poly(expr, x, y, z).terms():
        key = (i-k, j-k)
        data[key] = data.get(key, 0)+coeff
    return {key: value for key, value in data.items() if value}

def top_terms(expr):
    data = norm_one_terms(expr)
    if not data:
        return {}
    top = max(2*i-j for i, j in data)
    return {key: v for key, v in data.items() if 2*key[0]-key[1] == top}

assert top_terms((x*y*z-1)*x**7) == {}
assert top_terms((x*y*z-1)*x**7+y*z+x*y+x*z) == {(1, 1): 1, (0, -1): 1}
print(" Laurent identities and the two surviving highest-weight terms".strip())

# §35. Equal transverse inputs and the sheared Euclidean height.
b1, b2, delta = s.symbols("b1 b2 delta", real=True)
def pair_length(j, k):
    return (1+j*delta-2*(1+k*delta))**2+(1+k*delta)**2
assert s.expand((pair_length(b1, b2)-pair_length(0, 1)).diff(delta).subs(delta, 0)
                - (-2*b1+6*(b2-1))) == 0
for prime in [2, 3]:
    for row in product(range(-3, 4), repeat=3):
        a0, a1, a2 = row
        matrix = s.Matrix([[a0, prime*a2, prime*a1],
                           [a1, a0, prime*a2], [a2, a1, a0]])
        assert matrix.det() == D(prime, row)
print("sheared height derivative and 686 integral norms")

# §36. Enumerate actual order signatures, then certify optimal chain covers.
chains = [[frozenset()]]
for size in range(1, 11):
    new = []
    for chain in chains:
        new.append(chain+[chain[-1] | {size-1}])
        if len(chain) > 1:
            new.append([a | {size-1} for a in chain[:-1]])
    chains = new
    whole = frozenset(range(size))
    levels = [a for chain in chains for a in chain]
    assert len(set(levels)) == len(levels) == 2**size
    assert len(chains) == comb(size, size//2)
    orders = []
    for chain in chains:
        assert len(chain[0])+len(chain[-1]) == size
        assert all(a < b and len(a)+1 == len(b) for a, b in zip(chain, chain[1:]))
        order = sorted(chain[0])
        for a, b in zip(chain, chain[1:]):
            order.extend(b-a)
        order.extend(sorted(whole-chain[-1]))
        orders.append(order)
    covered = {frozenset(order[:j]) for order in orders for j in range(size+1)}
    assert covered == set(levels)
    if size <= 7:
        box = {frozenset(order[:order.index(0)]) for order in permutations(range(size))}
        assert len(box) == 2**(size-1)
print("box order signatures through seven clocks, optimal all-pairs covers through ten")

# §37. A genuine mixed fourth-order transverse form, obtained by
# squaring a sum of two norm blocks and shearing the axial coordinates.
p0, p1, t0, t1, t2, t3 = s.symbols("p0 p1 t0 t1 t2 t3")
coordinates = s.Matrix([p0, p1, t0, t1, t2, t3])
polynomial = ((p0+t0+2*t1)*(t0**2+t1**2)+(p1-t2)*(t2**2+t3**2))**2
projector = s.zeros(6)
projector[0, :], projector[1, :] = s.Matrix([[1, 0, 1, 2, 0, 0]]), s.Matrix([[0, 1, 0, 0, -1, 0]])
assert projector**2 == projector
gradient = s.Matrix([polynomial.diff(a) for a in coordinates])
assert s.expand(gradient.dot((6*projector-2*s.eye(6))*coordinates)) == 0
assert s.expand(gradient.dot((6*s.diag(1, 1, 0, 0, 0, 0)-2*s.eye(6))*coordinates)) != 0
print("degree six, contact four: one shear removes two wrong transverse degrees")

# §§38–43. Two parameter choices have the same first three jets and
# kernel restriction. The mixed square vanishes on a curved path.
from math import isqrt
xx, yy, hh, zz, ww, aa, tt = s.symbols("X Y h z w a t")
norm2 = xx**2-2*yy**2
def hard_form(param):
    return (hh**4+2*(norm2-hh**2)**2+2*(zz**2+ww**2-yy*hh)**2
            +2*hh**2*(zz-param*hh)**2)

coords = (xx, yy, hh, zz, ww)
ray = {xx: s.sqrt(2), yy: 1, hh: 0, zz: 0, ww: 0}
Hess = s.hessian(hard_form(aa), coords).subs(ray)
assert Hess.rank() == 2
for degree in range(4):
    for vars_ in combinations_with_replacement(coords, degree):
        expr = hard_form(aa)-hard_form(0)
        for variable in vars_:
            expr = expr.diff(variable)
        assert expr.subs(ray) == 0
assert (hard_form(aa)-hard_form(0)).subs(hh, 0) == 0
curve = {**ray, hh: tt**2, ww: tt}
assert s.expand(hard_form(aa).subs(curve)-(3+2*aa**2)*tt**8) == 0
doubled = {**ray, hh: 2*tt**2, ww: 2*tt}
assert s.expand(hard_form(aa).subs(doubled)).coeff(tt, 4) == 8
# Sharp real gap: introduce the nonnegative h^2 w^2 term,
# then every hit has w^3 = O(Y) by |w^2-Yh|<=1 and |hw|<=1 (z=0).
assert s.expand((hard_form(0)+hh**2*ww**2).subs(curve)) == 3*tt**8+tt**6
print("quartic jets through degree 3, Hessian rank 2, curved orders 8 and 6")

def four_squares_small(n):
    pairs = {}
    for i in range(isqrt(n)+1):
        for j in range(isqrt(n-i*i)+1):
            pairs[i*i+j*j] = i, j
    for u in pairs:
        if n-u in pairs:
            return pairs[u]+pairs[n-u]
    raise AssertionError(n)

px, py = 1, 0
hits = 0
for j in range(1, 10):
    px, py = 3*px+4*py, 2*px+3*py
    assert px % 2 == 1 and px*px-2*py*py == 1 and py <= px <= 2*py
    for seed in range(4):
        if seed**2 > py:
            continue
        top = isqrt(py-seed**2)
        slack = (top,)+four_squares_small(py-seed**2-top**2)
        assert sum(v*v for v in slack)+seed**2 == py
        assert sum(v*v for v in slack[1:]) <= 2*top
        assert hard_form(seed).subs({xx: px, yy: py, hh: 1, zz: seed,
                                    ww: s.sqrt(py-seed**2)}) == 1
        hits += 1
print("Pell levels 1..9:", hits, "exact completions with a prescribed first slack")

# §44. Exact quartic field norm, infinitesimal repair and coefficient cone.
xq = s.Matrix(s.symbols("X0:4"))
a0, a1, a2, a3 = xq
Aq = a0*a0+2*a2*a2-4*a1*a3
Bq = 2*a0*a2-a1*a1-2*a3*a3
u = s.Symbol('u')
def at(root):
    return sum(xq[i]*root**i for i in range(4))

def mod4(f):
    return s.rem(s.expand(f), u**4-2, u)

assert mod4(at(u)*at(-u)-Aq-u**2*Bq) == 0
assert mod4(at(s.I*u)*at(-s.I*u)-Aq+u**2*Bq) == 0
unit = mod4((1+u)**2*(1+u**2))
mul = s.Matrix.hstack(*(s.Matrix([mod4(unit*u**i).coeff(u, k) for k in range(4)])
                         for i in range(4)))
assert mul.det() == 1
for reading in (Aq, Bq):
    assert s.expand(reading.xreplace(dict(zip(xq, mul*xq)))-reading) == 0
for i, (lo, hi) in enumerate(((83, 85), (70, 72), (59, 60)), 1):
    assert lo**4 * 2**i < 100**4 < hi**4 * 2**i
pt = s.Matrix([1, 0, 0, 0])
for j in range(1, 51):
    pt = mul*pt
    assert Aq.xreplace(dict(zip(xq, pt))) == 1 and Bq.xreplace(dict(zip(xq, pt))) == 0
    if j >= 4:
        assert all(lo*pt[0] < 100*pt[i] < hi*pt[0]
                   for i, (lo, hi) in enumerate(((83, 85), (70, 72), (59, 60)), 1))
print("quartic field: relative norm, cone, unit, 50 powers verified")

# Recover the triangular correction of a 1,0,0,-1 flag after a shear.
V4 = s.Matrix(s.symbols("a b c d"))
change = s.Matrix([[1,2,-1,3],[0,1,0,4],[0,0,1,-2],[0,0,0,1]])
v0, v1, v2, v3 = change*V4
mixed = (v0*v3)**2+(v1**2+v2**2)**2
coeffs = s.symbols("e0:5")
J = s.Matrix([[1,*coeffs[:3]], [0,0,0,coeffs[3]],
              [0,0,0,coeffs[4]], [0,0,0,-1]])
action = sum(mixed.diff(a)*b for a,b in zip(V4,J*V4))
solutions = s.solve(s.Poly(action, *V4).coeffs(), coeffs, dict=True)
assert len(solutions) == 1
assert J.subs(solutions[0]) == change.inv()*s.diag(1,0,0,-1)*change
print("flag correction: all five unknown entries uniquely recovered")

# §§46–49. Follow the minimizing jet, then recover the two speeds.
aa, bb, cc, dd, tau = s.symbols("a b c d tau")
pell4 = (aa*bb-cc*dd)**2 + (aa*dd+bb*cc-cc**2-dd**2)**2 + (cc*dd)**2
slice4 = pell4.subs({aa: 1, cc: tau})
assert s.hessian(slice4, (bb, dd)).subs({bb: 0, dd: 0, tau: 0}) == 2*s.eye(2)
jet = {bb: 0, dd: 0}
for k in range(1, 6):
    terms = [s.expand(slice4.diff(r).subs(jet)).coeff(tau, k) for r in (bb, dd)]
    for r, t in zip((bb, dd), terms):
        jet[r] -= t*tau**k/2
    assert all(s.expand(slice4.diff(r).subs(jet)).coeff(tau, k) == 0 for r in (bb, dd))
assert [s.expand(jet[r]).coeff(tau, 2) for r in (bb, dd)] == [0, 1]
assert s.series(slice4.subs(jet), tau, 0, 7).removeO() == tau**6
assert s.expand(slice4.subs({bb: 0, dd: tau**2})) == 2*tau**6 + tau**8
assert s.simplify(pell4.subs({aa: tau**3, bb: tau**-3, cc: tau, dd: tau**-1})) == 1


def laurent_tests(curves, linear=False):
    """The two rank tests of Theorem 49.1, in embedding coordinates."""
    parts = {}
    separate = True
    for coeff in curves:
        moving = [v for i, v in coeff.items() if i]
        separate &= s.Matrix.hstack(*moving).rank() == len(moving)
        for i, v in coeff.items():
            if i:
                parts.setdefault(Q(i, max(coeff)), []).append(v)
    zero = s.zeros(curves[0][0].rows, 1)
    centre = zero if linear else curves[0][0]
    parts[0] = [c[0]-centre for c in curves]
    grouped = [s.Matrix.hstack(*columns) for columns in parts.values()]
    common = sum(p.rank() for p in grouped) == s.Matrix.hstack(*grouped).rank()
    return separate, common


eA, eB, eC, eD = [s.eye(4).col(j) for j in range(4)]
def paired_curve(d):
    return {d: eA, -d: eB, 1: eC, -1: eD, 0: s.zeros(4, 1)}


straight = {1: eA, -1: eB, 0: s.zeros(4, 1)}
folded = {**paired_curve(3), 2: eC, -2: eD}
offset = {**straight, 0: eA+eB}
assert laurent_tests([straight, paired_curve(3)], True) == (True, True)
assert laurent_tests([paired_curve(2), paired_curve(3)]) == (True, False)
assert laurent_tests([folded]) == (False, False)
assert laurent_tests([offset]) == (True, True)
assert laurent_tests([offset], True) == (True, False)
print("one free direction: residual order 6, Laurent identity, five descent tests")

def coupled_score(p):
    x, y, z, w = p
    m, n = x*x-2*y*y, z*z-2*w*w
    return (m-n)**2 + 4*(x*z-2*y*w-z*z-2*w*w)**2 + n*n


U2 = s.Matrix([[3, 4], [2, 3]])
advance = s.diag(U2**3, U2)
assert advance.det() == 1
off = s.Matrix([0, 0, 1, 0])
assert (coupled_score(off), coupled_score(advance*off)) == (6, 1158)
for base in [s.Matrix([1, 0, 1, 0]), s.Matrix([1, 0, 0, 0])]:
    prev = base
    for step in range(1, 61):
        point = advance*prev
        px, py, pz, pw = point
        assert coupled_score(point) == 1 and px % 2 == 1
        assert py <= px <= 2*py and 4*max(abs(pz), abs(pw)) <= py
        assert advance.inv()*point == prev and prev[1] < py
        if pw:
            assert py == 8*pw**3 + 3*pw
        prev = point
print("coupled quartic: 120 exact steps, off-curve score changes from 6 to 1158")

# §§50–52. Forced readout spaces can intersect in the original space.
# Row order on each component is (constant, A, A', C, C').
base = s.Matrix.vstack(s.eye(5), s.eye(5))


def separated_readings(a, b):
    rates = [0, 2*a, -2*a, a, -a, 0, 3*b, -3*b, b, -b]
    return s.Matrix.hstack(*(s.diag(*(int(r == t) for r in rates))*base
                             for t in sorted(set(rates))))


# The four alignment ratios come from {1,2} divided by {1,3}.
alignments = {Q(i, j) for i in (1, 2) for j in (1, 3)}
assert alignments == {Q(1, 3), Q(2, 3), Q(1), Q(2)}
costs = {r: separated_readings(r.denominator, r.numerator).rank()-base.rank()
         for r in alignments | {Q(4)}}
assert min(costs.values()) == 2 and {r for r in costs if costs[r] == 2} == {Q(1), Q(2, 3)}
first, second = separated_readings(1, 1), separated_readings(3, 2)
assert first.rank() + second.rank() - first.row_join(second).rank() == base.rank()
# Both new spaces have functions disagreeing at the geometric intersection.
glue = s.Matrix([[1]*5 + [-1]*5])
assert glue*base == s.zeros(1, 5)
assert any(glue*first) and any(glue*second)
print("two normal curves: 5 speed patterns, minimum price 2, common dimension 5")


def traced_score(x, y, c, h):
    return h**4 + 2*(x*x-2*y*y-h*h)**2 + 2*(c*c-2*x*h-2*h*h)**2


restore = s.diag(U2**-2, U2**-1)
assert restore.det() == 1
small = set()
for sign in (-1, 1):
    prev = s.Matrix([1, 0, sign*2, 0])
    for step in range(1, 61):
        point = restore.inv()*prev
        px, py, c, carry = map(int, point)
        assert px % 2 and py <= px <= 2*py and max(abs(c), 1) <= py
        assert traced_score(px, py, c, 1) == 1
        assert c*carry == 2*py and c*c-2*carry*carry == 4
        assert restore*point == prev and prev[1] < py
        if py <= 10000:
            small.add((px, py, c, 1))
        prev = point
# Budget one forces |h| <= 1 and x^2 = 2y^2+h^2, c^2 = 2xh+2h^2.
seen = set()
for py in range(1, 10001):
    for hval in (-1, 0, 1):
        px = isqrt(2*py**2+hval**2)
        if px % 2 and py <= px <= 2*py:
            c0 = isqrt(max(0, 2*px*hval+2*hval**2))
            for c in {c0, -c0}:
                if abs(c) <= py and traced_score(px, py, c, hval) <= 1:
                    seen.add((px, py, c, hval))
assert seen == small and len(small) == 4
# The two branches over the singularity have the same old record, opposite carry.
def trace_data(q):
    return (q**2, q**-2, q+1/q, 1)


assert trace_data(s.I) == trace_data(-s.I)
assert (s.I - 1/s.I) != (-s.I + 1/s.I)
print("folded quartic: 120 exact inverse steps, all 4 hits through y=10000, lost pair")

# §§53–55. The adaptive argument permits uneven gaps.
tests_vandermonde = 0
for indices in [(-1, 1), (-7, -2, 2, 7), (-5, -2, -1, 1, 2, 5)]:
    for gaps in combinations(range(8), len(indices)):
        mat = s.Matrix([[s.Integer(2)**(i*j) for i in indices] for j in gaps])
        assert mat.rank() == len(indices)
        tests_vandermonde += 1
print(f"common descendants: {tests_vandermonde} invertible fixed-gap matrices")

# Columns are affine readings. Rows are Laurent coefficients.
fold_readings = s.Matrix([[1,0,0,0], [0,1,0,0], [0,0,1,0],
                         [0,0,0,1], [0,0,0,1]])  # 0, 2, -2, 1, -1
assert fold_readings.rank() == 4 and fold_readings[[1, 3], :].rank() == 2
assert fold_readings[1:, :].rank() == 3
assert fold_readings.row_join(s.eye(5).col(4)).rank() == 5
translate_readings = s.Matrix([[1,0,0], [0,1,0], [0,0,1],
                               [1,1,1], [0,1,0], [0,0,1]])
binary = s.Matrix([0,0,0,1,0,0])
assert translate_readings.rank() == 3
full = translate_readings.row_join(binary)
assert full.rank() == 4
for mask in [(1,0,0), (0,1,0), (0,0,1)]:
    assert full.row_join(s.diag(*(2*mask))*translate_readings).rank() == 4
print("bounded register: 1/s restores rank, finite label fails, binary fixes translates")


def signed_sums(generators, budget):
    return {sum(a*b for a, b in zip(t, generators))
            for t in product(range(-budget, budget+1), repeat=len(generators))
            if sum(map(abs, t)) <= budget}


assert signed_sums([2, 3], 2) == set(range(-6, 7))
assert all(len(signed_sums([h0], 2)) == 5 for h0 in range(1, 10))
for budget in range(1, 5):
    generators = [d*3**j for j in range(budget) for d in [1, 2]]
    # Check the digit construction without enumerating all signed words.
    values = {sum(t[j]*3**j for j in range(budget)) for t in product(range(3), repeat=budget)}
    assert values == set(range(3**budget))
    assert all(3**j in generators and 2*3**j in generators for j in range(budget))
print("signed decoding: two generators at degree 2 cover 1..6, base 3 through degree 4")

# §§56–59. Count pairs and verify the exceptional determinant (68).
assert [(d, q) for d in range(1, 9, 2) for q in range(1, d, 2)
        if 2*q < d < 3*q] == [(7, 3)]
for m0 in range(2, 6):
    n0 = 2*m0-1
    for j0 in range(1, n0+1):
        cartan = s.Matrix(j0, j0, lambda i, j: 2*(i == j) - (abs(i-j) == 1))
        assert cartan.det() == j0+1
print("quartic surfaces: negative Cartan blocks through rank 9, intermediate pair (7,3)")

A, B, C, D, t, z, X, Y = s.symbols("A B C D t z X Y")
jet_vars = (A, B, C, D)
jet_mons = [s.prod(ix) for ix in combinations_with_replacement(jet_vars, 4)]
jet_g = 2-1/t
jet_one = (1, jet_g*t*z**3, z, t*z**2-(t-1)**2*z**3/t)
jet_two = (jet_g*z**3, 1, z**2-(t-1)**2*z**3, z)


def jet_column(monomial):
    column = []
    for values, hard in [(jet_one, (B, D)), (jet_two, (A, C))]:
        subst = dict(zip(jet_vars, values))
        for pol, count in [(monomial, 8), (monomial.diff(hard[0]), 4),
                           (monomial.diff(hard[1]), 4)]:
            value = s.expand(pol.subs(subst))
            column.extend(value.coeff(z, j) for j in range(count))
    return s.Matrix(column)


jets = s.Matrix.hstack(*(jet_column(m) for m in jet_mons))
columns = [i for i, m in enumerate(jet_mons)
           if m not in (A**2*B**2, A**2*B*D, A**2*D**2)]
minor = jets[:, columns]
assert minor.shape == (32, 32)
assert s.factor(minor.det(method="domain-ge")) == -t**2*(t-1)**13*(t+1)
assert jets.subs(t, -1).rank() == 31
for pol in (A*B-jet_g*C*D, t**2*(A*D-t*C**2)+B*C-D**2+(t-1)**2*C*D):
    for values in (jet_one, jet_two):
        rjet = s.expand(pol.subs(dict(zip(jet_vars, values))))
        assert all(s.cancel(rjet.coeff(z, j)) == 0 for j in range(4))
print("jet interpolation: 32 by 32 determinant -t^2(t-1)^13(t+1), exceptional rank 31")

P7 = A*B-3*C*D
R7 = A*D+B*C+C**2-D**2+4*C*D
W7 = (A*B**2*C + 3*A*B*C*D - A*B*D**2 + A*D**3 + B**2*C**2
      + 3*B*C**3 + 5*B*C**2*D - 2*B*C*D**2 + C**2*D**2 - 5*C*D**3 + D**4)
tau7 = {A: s.I*B, B: -s.I*A, C: s.I*D, D: -s.I*C}
assert s.expand(W7.xreplace(tau7)+W7-R7*(P7+R7)) == 0
assert all(s.expand(j.xreplace(tau7)-j) == 0 for j in (P7, R7))
F7 = P7**2+R7**2+s.sqrt(2)*(R7*(P7+R7)-2*W7)
critical7 = {A: 1, C: z, B: -3*z**3+(12+X)*z**4, D: -z**2+4*z**3+(-12+Y)*z**4}
test7 = s.expand(F7.subs(critical7))
cost7 = X**2+(1+s.sqrt(2))*Y**2+s.sqrt(2)*X*Y+16*s.sqrt(2)*Y+128*s.sqrt(2)
assert all(test7.coeff(z, j) == 0 for j in range(8))
assert s.expand(test7.coeff(z, 8)-cost7) == 0
assert 128*s.sqrt(2)-128/(s.Rational(1, 2)+s.sqrt(2)) > 0


def check_tail(model, readings, targets, indices):
    values = dict(zip(jet_vars, model))
    assert [s.expand(f.subs(values)) for f in readings] == targets
    coeff = s.Matrix([[s.expand(pol).coeff(z, j) for j in indices] for pol in model])
    assert coeff.shape == (4, 8) and coeff.rank() == 4
    for j in range(8):
        assert any(coeff.col(j))


check_tail((z**7+3*z**5, z**-7-3*z**-5, z**3+z, z**-3-z**-1),
           (P7, R7, W7, F7), [-8, 0, 0, 64], list(range(-7, 8, 2)))
print("seventh power: conjugation, positive order-8 minimum, score 64, rank 4 of 8")

P4 = A*B-C*D
R4 = A*D+B*C+C**2+D**2+4*C*D
G4 = -A**2*B**2+3*A*B*C*D+A*D**3+B*C**3
F4 = P4**2+R4**2-G4
U0 = D+C**2
squares = 2*(P4-C*U0/4)**2+R4**2+(7*C**2/8-U0)*U0**2
assert s.expand((F4-squares).subs(A, 1)) == 0
hard_4 = -z**2+4*z**3+Y*z**4
test4 = s.expand(F4.subs({A: 1, C: z, B: X*z**4+z*hard_4, D: hard_4}))
assert all(test4.coeff(z, j) == 0 for j in range(8))
assert s.expand(test4.coeff(z, 8)-2*(X-1)**2-(Y+16)**2-14) == 0
A4, C4 = z**4+3*z**3-z**2, z**2+z-1
check_tail((A4, A4.subs(z, 1/z), C4, C4.subs(z, 1/z)),
           (P4, R4, G4, F4), [8, 12, -48, 256], [j for j in range(-4, 5) if j])
assert s.expand(A4-A4.subs(z, -1-z)) != 0
print("fourth power: positive squares, order-8 minimum 14, score 256, rank 4 of 8")
