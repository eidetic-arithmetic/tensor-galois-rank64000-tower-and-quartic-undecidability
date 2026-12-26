"""Supported H² characters for a diagram. See Tensor-Genus, §§1-2.

Use SymPy 1.14 and localization.Diagram. A permutation p acts by e_i -> e_p[i].
A local character is a residue list evaluated on the columns of local[v].
At a real place use the same basis, with the norm relations imposed globally.
The caller supplies actual decomposition actions, the list of allowed local
characters for each candidate diagram and generators of its global centralizer.
"""
from itertools import product
from math import gcd
from sympy import Matrix, ZZ, diag, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form as hnf
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp

from localization import orbit_sums


def smith(a):
    """Integral U A V = D, including empty matrices."""
    if not a.cols or not a.rows:
        return a, eye(a.rows), eye(a.cols)
    return tuple(x.to_Matrix() for x in smith_normal_decomp(
        DomainMatrix.from_Matrix(a).convert_to(ZZ)))


def integer_kernel(a):
    if a.is_zero_matrix:
        return eye(a.cols)
    d, _, v = smith(a)
    rank = sum(int(x != 0) for x in d.diagonal())
    return v[:, rank:]


def mod_tuple(column, m):
    return tuple(int(v) % m for v in column)


def permute_rows(mat, p):
    if sorted(p) != list(range(mat.rows)):
        raise ValueError("expected a permutation of the triple basis")
    inv = [0]*mat.rows
    for i,j in enumerate(p):
        inv[j] = i
    return mat[inv, :]


def one_variable(a, b, m):
    """Solve a*x = b in Z/m."""
    g = gcd(a, m)
    if b % g:
        return ()
    step = m//g
    x = (b//g*pow(a//g, -1, step)) % step if step > 1 else 0
    return range(x, m, step)


def solve_smith(reduction, rhs, m):
    """Enumerate only solutions of simultaneous inhomogeneous congruences."""
    d, u, v = reduction
    b = mod_tuple(u*rhs, m)
    if any(b[d.cols:]):
        return
    ranges = []
    for i in range(d.cols):
        if i < d.rows:
            ranges.append(one_variable(int(d[i,i]), b[i], m))
        else:
            ranges.append(range(m))
        if not ranges[-1]:
            return
    for x in product(*ranges):
        yield mod_tuple(v*Matrix(len(x),1,x),m)


class Presentation:
    def __init__(self, boundary, global_action, finite, real=None):
        """finite maps each name to generators, real maps to the involution.

        Include a finite place for each cyclic conjugacy class (also split).
        Supply noncyclic ramified actions if present. Complex places contribute 0.
        """
        real = real or {}
        if not finite or set(real) & set(finite):
            raise ValueError("use disjoint labels and include finite representatives")
        self.places = list(finite)+list(real)
        self.n = n = boundary.cols
        self.r = len(self.places)
        self.boundary = boundary
        self.real = dict(real)

        def fixed(group):
            for p,q in group:
                if sorted(q) != list(range(boundary.rows)) or boundary.extract(q,p) != boundary:
                    raise ValueError("the action does not preserve the boundary")
            return orbit_sums(n, [p for p,q in group])

        gfix = fixed(global_action)
        for p,q in real.values():
            if any(p[p[j]] != j for j in range(n)):
                raise ValueError("complex conjugation must square to one")
        blocks = [fixed(group) for group in finite.values()]+[fixed([t]) for t in real.values()]
        self.local = {v: hnf(b*integer_kernel(boundary*b))
                      for v,b in zip(self.places,blocks)}
        ambient = diag(*blocks)
        delta = zeros((self.r-1)*boundary.rows, self.r*n)
        for j in range(1,self.r):
            s = slice((j-1)*boundary.rows,j*boundary.rows)
            delta[s,:n] = -boundary
            delta[s,j*n:(j+1)*n] = boundary
        self.basis = hnf(ambient*integer_kernel(delta*ambient))
        self.dim = self.basis.cols
        rows = list(self.basis.T.rref()[1])
        self._rows = rows
        self._inv = self.basis[rows,:].inv()

        def embed(i, small):
            ans = zeros(self.r*n,small.cols)
            ans[i*n:(i+1)*n,:] = small
            return ans
        denominator = [Matrix.vstack(*([gfix]*self.r))]
        m = integer_kernel(boundary)
        for v,(p,_) in real.items():
            denominator.append(embed(self.places.index(v),m+permute_rows(m,p)))
        self.relations = self.coordinates(Matrix.hstack(*denominator))
        self.insert = {v:self.coordinates(embed(i,self.local[v]))
                       for i,v in enumerate(self.places)}
        constraints = Matrix.hstack(self.relations,*(self.insert[v] for v in self.places))
        self._solver = smith(constraints.T)

    def coordinates(self, vectors):
        coeffs = self._inv*vectors[self._rows,:]
        if any(not x.is_Integer for x in coeffs) or self.basis*coeffs != vectors:
            raise ValueError("not in the common-boundary lattice")
        return coeffs

    def act(self, p, target=None):
        """Map of lattice generators into target. Characters pull back by transpose."""
        target = self if target is None else target
        if self.places != target.places or self.n != target.n:
            raise ValueError("matching place order and triple degree required")
        rows = [permute_rows(self.basis[i*self.n:(i+1)*self.n,:],p)
                for i in range(self.r)]
        return target.coordinates(Matrix.vstack(*rows))

    def local_action(self, v, p, target=None):
        """Local lattice matrix of a diagram map, even if it is only local."""
        target = self if target is None else target
        moved = permute_rows(self.local[v], p)
        coeffs, freedom = target.local[v].gauss_jordan_solve(moved)
        if freedom.rows or any(not x.is_Integer for x in coeffs):
            raise ValueError("map is not integral on the local fixed lattices")
        return coeffs

    def from_weights(self, weights, modulus):
        """Evaluate a list of ambient local Brauer weights when it descends."""
        stacked = sum((list(weights.get(v,(0,)*self.n)) for v in self.places),[])
        char = self.basis.T*Matrix(len(stacked),1,stacked)
        if any(mod_tuple(self.relations.T*char, modulus)):
            raise ValueError("listed weights do not descend to the quotient")
        return mod_tuple(char,modulus)

    def restrictions(self, char, modulus):
        x = Matrix(self.dim,1,char)
        return {v:mod_tuple(a.T*x,modulus) for v,a in self.insert.items()}

    def lifts(self, local, modulus):
        """Complete fiber of this local tuple with denominators dividing modulus."""
        if modulus < 1:
            raise ValueError("positive denominator required")
        rhs = [0]*self.relations.cols
        for v in self.places:
            if len(local[v]) != self.local[v].cols:
                raise ValueError("wrong number of local invariants")
            rhs.extend(local[v])
        yield from solve_smith(self._solver,Matrix(len(rhs),1,rhs),modulus)

    def orbits(self, allowed, modulus, permutations):
        """Exact list of global orbits for one action given its local possibilities.

        Use modulus e*|G| for the general bound from Theorem 1.1.
        """
        left = set()
        for choices in product(*(allowed[v] for v in self.places)):
            left.update(self.lifts(dict(zip(self.places,choices)),modulus))
        actions = [self.act(p).T for p in permutations]
        while left:
            first = min(left)
            todo = [first]
            orbit = {first}
            for x in todo:
                for a in actions:
                    y = mod_tuple(a*Matrix(self.dim,1,x),modulus)
                    if y not in orbit:
                        if y not in left:
                            raise ValueError("local options are not centralizer invariant")
                        todo.append(y)
                        orbit.add(y)
            left -= orbit
            yield tuple(sorted(orbit))


# The two permutations encode all diagram automorphisms faithfully:
# every higher digit is read on a triple.
def freeze(action):
    return tuple(tuple(p) for p in action)


def compose(a, b):
    return tuple(tuple(p[i] for i in q) for p,q in zip(a,b))


def inverse(a):
    answer = []
    for p in a:
        q = [None]*len(p)
        for i,j in enumerate(p):
            q[j] = i
        answer.append(tuple(q))
    return tuple(answer)


def identity(d):
    return tuple(tuple(range(t)) for t in (d.boundary.cols,d.boundary.rows))


def diagram_generators(d):
    """Adjacent transpositions conditional on the strict superlabel values."""
    for h, n in d.labels.items():
        parents = [j for j in d.labels if set(h) < set(j)]
        for x in product(*(range(d.labels[j]) for j in parents)):
            for t in range(n-1):
                def move(f, digits):
                    a = digits[f]
                    if f == h and tuple(digits[j] for j in parents) == x and a in (t,t+1):
                        return 2*t+1-a
                    return a
                yield freeze(d.action(move))


def closure(unit, generators):
    generators = tuple(map(freeze,generators))
    out = [unit]
    seen = {unit}
    for a in out:
        for g in generators:
            v = compose(g,a)
            if v not in seen:
                seen.add(v)
                out.append(v)
    return tuple(out)


def action_candidates(d, generators, groups):
    """Step 1. groups maps place names to lists of generators in the old G.

    Return image maps on G, global centralizer and all local intertwiners.
    Uses elementary enumeration. Intended for small diagram groups.
    """
    unit = identity(d)
    W = closure(unit,diagram_generators(d))
    gens = tuple(map(freeze,generators))
    G = closure(unit,gens)
    groups = {v:tuple(map(freeze,gs)) for v,gs in groups.items()}
    if set(G)-set(W) or any(set(s)-set(G) for s in groups.values()):
        raise ValueError("expected local subgroups of the global diagram action")
    rev = {w:inverse(w) for w in W}
    def conjugate(w, a):
        return compose(w,compose(a,rev[w]))
    classes = [sorted({conjugate(w,g) for w in W}) for g in gens]

    def extend(i, centralizer, images):
        if i < len(gens):
            remaining = set(classes[i])
            while remaining:
                a = min(remaining)
                orbit = {w:conjugate(w,a) for w in centralizer}
                remaining -= set(orbit.values())
                new = tuple(w for w,b in orbit.items() if b == a)
                yield from extend(i+1,new,images+(a,))
            return
        image = {unit:unit}
        for h in G:
            for g,a in zip(gens,images):
                k,b = compose(g,h),compose(a,image[h])
                if image.setdefault(k,b) != b:
                    return
        if len(set(image.values())) != len(G):
            return
        local = {}
        for v,gs in groups.items():
            possible = tuple(w for w in W if all(compose(w,h)==compose(image[h],w) for h in gs))
            if not possible:
                return
            local[v] = possible
        yield image,centralizer,local
    yield from extend(0,W,())


def genus(d, generators, finite, real, local, period):
    """Steps 1-4 on small examples. Local values are residues modulo period.

    Input is assumed to be admissible data of a form. Caller supplies every
    required place. Yields (image, presentation, modulus, orbit of characters).
    """
    groups = {**finite,**{v:[a] for v,a in real.items()}}
    original = Presentation(d.boundary,generators,finite,real)
    for action,cw,transports in action_candidates(d,generators,groups):
        new_finite = {v:[action[freeze(a)] for a in gs] for v,gs in finite.items()}
        new_real = {v:action[freeze(a)] for v,a in real.items()}
        new = Presentation(d.boundary,[action[freeze(a)] for a in generators],new_finite,new_real)
        m = period*len(action)
        allowed = {}
        for v,ws in transports.items():
            x = Matrix(len(local[v]),1,local[v])*len(action)
            if x.is_zero_matrix:
                allowed[v] = {(0,)*new.local[v].cols}
                continue
            allowed[v] = {mod_tuple(new.local_action(v,inverse(w)[0],original).T*x,m)
                          for w in ws}
        for orbit in new.orbits(allowed,m,[w[0] for w in cw]):
            yield action,new,m,orbit
