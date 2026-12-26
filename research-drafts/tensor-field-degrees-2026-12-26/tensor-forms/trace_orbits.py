"""Exact rational trace-tensor recognition, comparison and field witnesses.

Usage: python3 -B trace_orbits.py input.json [output.json]
Input is an object {"left": cube, "right": cube}. Put integer or string
rational entries in [i][j][k] order. Output field and matrix coefficients
are rational strings, constant first. Requires SymPy 1.14.
"""
from dataclasses import dataclass
from itertools import chain, count, product
from math import factorial
from random import Random
from sympy import Rational, Matrix, Poly, QQ, eye, resultant, symbols, zeros
from sympy.polys.matrices import DomainMatrix as DM

x, z = symbols("x z")


class NotTrace(ValueError):
    """Input does not have the required geometric trace type."""


def entry(t):
    import re
    if type(t) is int or getattr(t, "is_Rational", False):
        return Rational(t)
    if isinstance(t, str) and re.fullmatch(r"[+-]?\d+(?:/\d+)?", t):
        return Rational(t)
    raise ValueError("entries must be integers or rational strings")


def rational_cube(data):
    slices = tuple(Matrix(s) if hasattr(s, "shape") else Matrix(
        [[entry(t) for t in row] for row in s]) for s in data)
    n = len(slices)
    if not n or any(s.shape != (n, n) for s in slices):
        raise NotTrace("expected a nonempty n by n by n cube")
    if any(not a.is_Rational for s in slices for a in s):
        raise ValueError("entries must be exact rational numbers")
    return slices


def vectors(n, degree):
    """Fast probes first, followed by a deterministic hitting grid."""
    yield from (tuple(row) for row in eye(n).tolist())
    yield (1,)*n
    yield tuple(range(1, n+1))
    rng = Random(60781)
    for _ in range(16):
        yield tuple(rng.randrange(-n, n+1) for _ in range(n))
    yield from product(range(degree+1), repeat=n)


def combination(a, cells):
    return sum((u*s for u, s in zip(a, cells) if u), zeros(len(cells)))


@dataclass
class Trace:
    polynomial: Poly
    left: Matrix
    cyclic: Matrix
    slice: Matrix


def recognize(data):
    """Return a squarefree algebra model and the matrices for evaluation."""
    cube = rational_cube(data)
    n = len(cube)
    for a in vectors(n, n):
        s = combination(a, cube)
        if s.det():
            break
    else:
        raise NotTrace("every first-leg contraction is singular")
    inv = s.inv()
    cells = [t*inv for t in cube]
    if any(u*v != v*u for i, u in enumerate(cells) for v in cells[:i]):
        raise NotTrace("normalized contractions fail to commute")
    gram = Matrix(n, n, lambda i, j: (cells[i]*cells[j]).trace())
    if not gram.det():
        raise NotTrace("trace pairing is degenerate")
    for a in vectors(n, n*(n-1)):
        h = combination(a, cells)
        f = Poly(h.charpoly(x).as_expr(), x, domain=QQ)
        if f.is_sqf:
            break
    else:
        raise ArithmeticError("simple spectrum certificate missing")
    powers = [eye(n)]
    for _ in range(1, n):
        powers.append(powers[-1]*h)
    for coords in vectors(n, n):
        v = Matrix(coords)
        basis = Matrix.hstack(*(u*v for u in powers))
        if basis.det():
            break
    else:
        raise ArithmeticError("cyclic vector certificate missing")
    left = basis.inv()*Matrix.hstack(*(u*v for u in cells))
    return Trace(f, left, basis, s)


def as_expr(coeffs, var):
    r = 0
    for a in coeffs:
        r = r*var + a
    return r


def factors(p, K):
    return [g.monic() for g, e in p.set_domain(K).factor_list()[1]]


def extend(p, g):
    """Adjoin a root of an irreducible factor g over QQ[z]/p."""
    if p.degree() == 1:
        return g.set_domain(QQ), 0
    # Norm of g(x-t*z). A squarefree norm separates all embeddings.
    terms = [as_expr(a.to_list(), z) for a in g.rep.to_list()]
    for t in count(1):
        val = as_expr(terms, x-t*z)
        q = Poly(resultant(p.as_expr().subs(x,z), val, z), x, domain=QQ).monic()
        if q.degree() == p.degree()*g.degree() and q.is_sqf:
            return q, t


def split(f, g):
    """Construct the common splitting field. No Galois group input."""
    p, K = Poly(x, x, domain=QQ), QQ
    history = []
    while True:
        groups = [factors(h, K) for h in (f, g)]
        more = [h for col in groups for h in col if h.degree() > 1]
        if not more:
            break
        chosen = min(more, key=lambda h: h.degree())
        side = 0 if chosen in groups[0] else 1
        p, t = extend(p, chosen)
        terms = [[a] if K==QQ else a.to_list() for a in chosen.rep.to_list()]
        history.append((p.degree(), t, side, terms))
        K = QQ.alg_field_from_poly(p, 'u')
    result = []
    for fs, polynomial in zip(groups, (f, g)):
        if len(fs) != polynomial.degree() or any(q.degree()!=1 for q in fs):
            raise ArithmeticError("incomplete splitting field")
        result.append(tuple(-h.rep.to_list()[-1] for h in fs))
    # Replay the simple extensions inside the final field. Factoring the
    # final generator polynomial over itself would be far more costly.
    roots = [K.zero]
    for degree, t, side, terms in history:
        new = []
        for r in roots:
            coeffs = [evaluate([K.convert(a) for a in cs], r, K) for cs in terms]
            for y in result[side]:
                if evaluate(coeffs, y, K) == K.zero:
                    new.append(y+K(t)*r)
        if len(new) != degree or len(set(new)) != degree:
            raise ArithmeticError("incomplete embedding table")
        roots = new
    return p, K, *result, tuple(roots)


def evaluate(coeffs, a, K):
    y = K.zero
    for u in coeffs:
        y = y*a + u
    return y


def conjugate(a, root, K):
    if K == QQ:
        return a
    y = K.zero
    for t in a.to_list():
        y = y*root + K.convert(t)
    return y


def compose(s, t):
    return tuple(s[i] for i in t)


def actions(K, labels, conjugates):
    def perm(root, alphabet):
        return tuple(alphabet.index(conjugate(a, root, K)) for a in alphabet)
    return tuple(tuple(perm(root, alphabet) for alphabet in labels) for root in conjugates)


def subgroup_table(G):
    """All subgroups, as sets of indices in the faithful permutation action."""
    m = len(G)
    table = [[G.index(tuple(compose(u,v) for u,v in zip(s,t))) for t in G] for s in G]
    unit = next(i for i in range(m) if table[i]==list(range(m)))
    trivial = frozenset([unit])
    seen, todo = {trivial}, [trivial]
    while todo:
        H = todo.pop()
        for a in range(m):
            if a in H:
                continue
            group, queue = set(H), list(H)
            while queue:
                w = queue.pop()
                for g in (*H, a):
                    v = table[w][g]
                    if v not in group:
                        group.add(v)
                        queue.append(v)
            J = frozenset(group)
            if J not in seen:
                seen.add(J)
                todo.append(J)
    return sorted(seen, key=lambda H: (-len(H),sorted(H))), table


def matching(G, H):
    """Equivariant bijection by matching transitive orbits with equal stabilizers."""
    n = len(G[0][0])
    result, used = [-1]*n, set()
    for i in range(n):
        if result[i] >= 0:
            continue
        j = next((j for j in range(n) if j not in used and
                  all((G[s][0][i] == i) == (G[s][1][j] == j) for s in H)), None)
        if j is None:
            return None
        for s in H:
            b = G[s][1][j]
            result[G[s][0][i]] = b
            used.add(b)
    return result


def symmetric(H, table):
    """The kernel on left cosets is the core of H."""
    m = len(table)
    # An element t lies in the core iff t*s belongs to sH for every s.
    kernel = set(H)
    for s in range(m):
        coset = {table[s][h] for h in H}
        kernel = {t for t in kernel if table[t][s] in coset}
    return m == len(kernel)*factorial(m//len(H))


def domain_matrix(matrix, K):
    return DM.from_Matrix(matrix).convert_to(K).to_dense()


def diagonalizers(model, roots, K):
    n = len(roots)
    V = DM([[a**j for j in range(n)] for a in roots], (n,n), K)
    E = V.matmul(domain_matrix(model.cyclic.inv(), K))
    return (V.matmul(domain_matrix(model.left, K)), E.inv().transpose(),
            E.matmul(domain_matrix(model.slice, K)))


def coordinates(a, K, m):
    cs = [a] if K == QQ else a.to_list()[::-1]
    return [Rational(t) for t in cs] + [0]*(m-len(cs))


def fixed_model(K, H, roots):
    """Minimal polynomial and conversion into a power basis of the fixed field."""
    m, d = len(roots), len(roots)//len(H)
    if d == 1:
        def rational(a):
            row = coordinates(a,K,m)
            if any(row[1:]):
                raise ArithmeticError("nonrational matrix entry")
            return [str(row[0])]
        return ["0", "1"], rational
    sums = [sum((roots[i]**j for i in H), K.zero) for j in range(1, m)]
    # Small traces first. If no individual trace generates, a generic
    # moment curve avoids the finitely many proper intermediate fields.
    general = (evaluate(sums[::-1], K(t), K) for t in count(1))
    for b in chain(sums,general):
        powers = Matrix([coordinates(b**j,K,m) for j in range(d+1)]).T
        rows = list(powers[:,:d].T.rref()[1])
        if len(rows) == d:
            break
    sub = powers.extract(rows, list(range(d)))
    inv = sub.inv()
    f = -inv*powers.extract(rows, [d])
    if powers[:,:d]*f + powers[:, d] != zeros(m,1):
        raise ArithmeticError("invalid fixed field generator")

    def express(a):
        vector = Matrix(coordinates(a, K, m))
        co = inv*vector.extract(rows,[0])
        if powers[:,:d]*co != vector:
            raise ArithmeticError("coefficient outside fixed field")
        return list(map(str, co))
    return [*map(str, f),"1"], express


def witness(K, conjugates, H, permutation, first, second):
    """Produce changes sending the right trilinear form to the left by pullback."""
    p, encode = fixed_model(K, H, conjugates)
    n = len(permutation)
    matrices = []
    for A, B in zip(first, second):
        change = B.extract(permutation, list(range(n))).inv().matmul(A)
        matrices.append([[encode(a) for a in row] for row in change.to_list()])
    return dict(degree=len(p)-1, polynomial=p, changes=matrices)


def verify(left, right, w):
    """Independent witness replay using just the input cubes and output field."""
    first, second = rational_cube(left), rational_cube(right)
    n, d = len(first), w["degree"]
    f = Poly.from_list([entry(a) for a in w["polynomial"]][::-1],x,domain=QQ)
    if len(second) != n or d < 1 or f.degree()!=d or not f.is_irreducible:
        return False
    K = QQ if d==1 else QQ.alg_field_from_poly(f, 'v')
    r = K.zero if d==1 else K.unit

    def decode(cs):
        if len(cs)!=d:
            raise ValueError("wrong power basis length")
        return evaluate([K.convert(entry(a)) for a in cs[::-1]], r, K)
    changes = [DM([[decode(cs) for cs in row] for row in M],(n,n),K)
               for M in w["changes"]]
    if len(changes)!=3 or any(M.det()==K.zero for M in changes):
        return False
    U,V,W = changes
    rows = U.to_list()
    cells = [V.transpose().matmul(domain_matrix(t,K)).matmul(W) for t in second]
    for i, s in enumerate(first):
        val = cells[0].scalarmul(rows[0][i]).to_dense()
        for j in range(1,n):
            val = val.add(cells[j].scalarmul(rows[j][i]).to_dense())
        if val.to_list()!=domain_matrix(s,K).to_list():
            return False
    return True


def solve(left, right, certificates=True):
    """Exact field degrees for rational trace cubes. Report divisibility minima."""
    models = [recognize(left), recognize(right)]
    f,g = [a.polynomial for a in models]
    if f.degree()!=g.degree():
        raise ValueError("cube sizes must agree")
    p,K,u,v,c = split(f, g)
    group = actions(K, (u,v), c)
    if len(set(group))!=p.degree():
        raise ArithmeticError("nonfaithful action")
    subs, table = subgroup_table(group)
    m = len(group)
    some, prim, sym = {}, {}, {}
    for H in subs:
        bij = matching(group, H)
        if bij is None:
            continue
        d = m//len(H)
        some.setdefault(d,(H,bij))
        if not any(H<J and len(J)<m for J in subs):
            prim.setdefault(d,(H,bij))
            if symmetric(H,table):
                sym.setdefault(d,(H,bij))
    minima = sorted(d for d in some if all(d==e or d%e for e in some))
    answer = dict(splitting_degree=m, subgroup_count=len(subs),
                  field_multiples=minima,
                  primitive_degrees="all" if 1 in some else sorted(prim),
                  symmetric_degrees="all" if 1 in some else sorted(sym))
    if certificates:
        first, second = [diagonalizers(model, roots, K)
                         for model,roots in zip(models,(u,v))]
        witnesses = []
        wanted = {d:some[d] for d in minima}
        if 1 not in some:
            wanted.update(prim)
            wanted.update(sym)
        for d,(H,bij) in sorted(wanted.items()):
            proof = witness(K,c,H,bij,first,second)
            if not verify(left,right,proof):
                raise ArithmeticError("failed change of basis")
            witnesses.append(proof)
        answer['witnesses'] = witnesses
    return answer


if __name__=="__main__":
    import argparse
    import json
    from pathlib import Path
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path, nargs="?")
    parser.add_argument("--degrees-only", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    response = solve(data["left"],data["right"],not args.degrees_only)
    txt = json.dumps(response, indent=2)+"\n"
    if args.output:
        args.output.write_text(txt)
    else:
        print(txt,end="")
