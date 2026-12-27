"""Exact dyadic phase buffers and elementary stabilization matrices."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb, isqrt


@dataclass(frozen=True)
class Group:
    orders: tuple

    @property
    def points(self):
        return tuple(product(*(range(n) for n in self.orders)))

    @property
    def zero(self):
        return (0,) * len(self.orders)

    def add(self, x, y):
        return tuple((a+b)%n for a,b,n in zip(x,y,self.orders))

    def scale(self, x, k):
        return tuple(k*a%n for a,n in zip(x,self.orders))

    def exponent(self, char, x, roots):
        return sum(a*b*(roots//n) for a,b,n in zip(char,x,self.orders))%roots

    def join(self, other):
        return Group(self.orders + other.orders)


@dataclass(frozen=True)
class Roots:
    """Exact coefficients of Q(zeta_m) for a two-power modulus m."""

    m: int

    def __post_init__(self):
        if self.m<2 or self.m&(self.m-1):
            raise ValueError("expected a nontrivial power of two")

    @property
    def zero(self):
        return (0,)*(self.m//2)

    def phase(self, exponent):
        d = self.m//2
        e = exponent%self.m
        return tuple((1 if e<d else -1) if i==e%d else 0 for i in range(d))

    @property
    def one(self):
        return self.phase(0)

    def add(self,a,b):
        return tuple(x+y for x,y in zip(a,b))

    def scale(self,a,k):
        return tuple(k*x for x in a)

    def total(self,values):
        out = self.zero
        for a in values:
            out = self.add(out,a)
        return out

    def shift(self,a,k):
        return self.total(self.scale(self.phase(j+k),x) for j,x in enumerate(a) if x)

    def conj(self,a):
        return self.total(self.scale(self.phase(-j),x) for j,x in enumerate(a) if x)

    def times(self,a,b):
        return self.total(self.shift(self.scale(a,x),j) for j,x in enumerate(b) if x)

    def norm(self,a):
        return self.times(a,self.conj(a))

    def logarithm(self,a):
        return next((j for j in range(self.m) if self.phase(j)==a),None)


def refinement(group, matrix, m):
    """Find eta with eta(x+y)=eta(x)eta(y)/c(x,y) in phase exponents."""
    linear = []
    for i,e in enumerate(group.orders):
        a = matrix[i][i]
        b = next((x for x in range(m) if (e*x-comb(e,2)*a)%m==0),None)
        if b is None:
            raise ValueError("the diagonal admits no cyclic refinement in these roots")
        linear.append(b)
    out = {}
    for x in group.points:
        local = sum(b*t-matrix[i][i]*comb(t,2)
                    for i,(b,t) in enumerate(zip(linear,x)))
        mixed = sum(matrix[i][j]*x[i]*x[j] for i in range(len(x)) for j in range(i+1,len(x)))
        out[x] = (local-mixed)%m
    return out


def pairing(matrix,x,y,m):
    return sum(a*b*c for a,row in zip(x,matrix) for b,c in zip(row,y))%m


def fourier_translate(group, phases, roots):
    """A character with nonzero weighted sum on the indicated support."""
    for char in group.points:
        shifted = {x:(e+group.exponent(char,x,roots.m))%roots.m for x,e in phases.items()}
        total = roots.total(roots.phase(e) for e in shifted.values())
        if total!=roots.zero:
            return char,shifted,total
    raise ValueError("empty support")


def mixed_pairing(phase, x, y, group, m):
    return (phase[x]+phase[y]-phase[group.add(x,y)])%m


def realize_buffer(left,right,embed_left,embed_right,eta,edge_pair,roots):
    """Two copies per coordinate, suppressing coordinates outside H_Z."""
    HL = {target:source for source,target in embed_left.items()}
    HR = {target:source for source,target in embed_right.items()}
    hzL = len(next(iter(embed_left)))
    hzR = len(next(iter(embed_right)))

    def multipliers(coordinate, embeddings, phase_at):
        if coordinate not in embeddings:
            return (0,roots.m//2)
        t = phase_at(embeddings[coordinate])
        return t,t

    rows = {x:multipliers(x,HL,lambda z:eta[z+(0,)*hzR]) for x in left.points}
    cols = {y:multipliers(y,HR,lambda z:eta[(0,)*hzL+z]) for y in right.points}
    assignment = {}
    for x,y in product(left.points,right.points):
        assignment[x+y] = roots.total(roots.phase(edge_pair(x,y)+a+b)
                                       for a,b in product(rows[x],cols[y]))
    return rows,cols,assignment


def weyl_characteristic(group, function, roots):
    points = group.points
    norm = roots.total(roots.norm(f) for f in function.values())
    if not norm[0] or any(norm[1:]):
        raise ValueError("expected a nonzero function with rational squared norm")
    out = {}
    for u in points:
        shifted = tuple((x,roots.times(roots.conj(f),function[group.add(x,u)]))
                        for x,f in function.items() if f!=roots.zero)
        for chi in points:
            numerator = roots.total(roots.shift(f,group.exponent(chi,x,roots.m)) for x,f in shifted)
            out[u,chi] = roots.scale(numerator,Fraction(1,norm[0]))
    return out


@dataclass(frozen=True)
class EvenWeyl:
    """Projective characteristic and phase tuple data on a doubled group."""

    group: Group
    roots: Roots
    characteristic: dict
    stabilizer: frozenset
    orthogonal: frozenset
    classes: dict
    representatives: dict

    def add(self,s,t):
        return self.group.add(s[0],t[0]),self.group.add(s[1],t[1])

    def subtract(self,s,t):
        return self.add(s,(self.group.scale(t[0],-1),self.group.scale(t[1],-1)))

    def epsilon(self,s,t):
        return self.group.exponent(t[1],s[0],self.roots.m)

    def tuple_value(self,lifts):
        total = self.group.zero,self.group.zero
        for s in lifts:
            total = self.add(total,s)
        t = self.representatives[self.classes[total]]
        k = self.subtract(total,t)
        d = self.roots.logarithm(self.characteristic[k])-self.epsilon(t,k)
        epsilon = sum(self.epsilon(s,t) for i,s in enumerate(lifts) for t in lifts[i+1:])
        numerator = self.roots.one
        for s in lifts:
            numerator = self.roots.times(numerator,self.characteristic[s])
        return self.roots.shift(numerator,-d-epsilon)


def even_record(primal,function,roots):
    doubled = primal.join(primal)
    c = weyl_characteristic(doubled,function,roots)
    K = frozenset(s for s,a in c.items() if roots.norm(a)==roots.one)
    m = roots.m

    def epsilon(s,t):
        return doubled.exponent(t[1],s[0],m)

    L = frozenset(s for s in c if all((epsilon(s,k)-epsilon(k,s))%m==0 for k in K))
    classes = {s:min((doubled.add(s[0],k[0]),doubled.add(s[1],k[1])) for k in K) for s in L}
    d = len(primal.orders)
    E = (s for s in L if primal.add(s[1][:d],s[1][d:])==primal.zero)
    representatives = {}
    for s in sorted(E):
        representatives.setdefault(classes[s],s)
    return EvenWeyl(doubled,roots,c,K,L,classes,representatives)


def identity(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


def transpose(A):
    return tuple(zip(*A))


def mm(A,B,m):
    return tuple(tuple(sum(a*b for a,b in zip(row,col))%m for col in zip(*B)) for row in A)


def gram(A,G,m):
    return mm(transpose(A),mm(G,A,m),m)


def blockdiag(*blocks):
    n = sum(map(len,blocks))
    result = [[0]*n for _ in range(n)]
    offset = 0
    for block in blocks:
        for i,row in enumerate(block):
            for j,a in enumerate(row):
                result[offset+i][offset+j] = a
        offset += len(block)
    return tuple(map(tuple,result))


def embed(A, indices, n):
    out = [list(r) for r in identity(n)]
    for i,u in enumerate(indices):
        for j,v in enumerate(indices):
            out[u][v] = A[i][j]
    return tuple(map(tuple,out))


def tensor_identity(A,d):
    return tuple(tuple(value*int(i==j) for value in row for j in range(d))
                 for row in A for i in range(d))


def inverse_mod(A,m):
    from sympy import Matrix

    result = Matrix(A).inv_mod(m)
    return tuple(tuple(map(int,row)) for row in result.tolist())


def quaternion_left(a,b,c,d):
    return ((a,-b,-c,-d),(b,a,-d,c),(c,d,a,-b),(d,-c,b,a))


def quaternion_sign(m):
    vectors = product(range(isqrt(m-1)+1),repeat=4)
    return quaternion_left(*next(v for v in vectors if sum(x*x for x in v)==m-1))


def ninth_to_hyperbolic(b,m):
    """Congruence from nine copies of b to four hyperbolic blocks and b."""
    size = len(b)
    n = 9*size
    coords = lambda j: tuple(range(j*size,(j+1)*size))
    changed = embed(tensor_identity(quaternion_sign(m),size),
                    sum((coords(j) for j in range(4,8)),()),n)
    triple = tensor_identity(((1,0,1),(1,-1,1),(0,1,-1)),size)
    for j in range(4):
        indices = coords(j)+coords(j+4)+coords(8)
        changed = mm(changed,embed(triple,indices,n),m)
        changed = mm(changed,embed(inverse_mod(b,m),coords(j+4),n),m)
    ordered = sum((coords(j)+coords(j+4) for j in range(4)),())+coords(8)
    return tuple(tuple(row[j] for j in ordered) for row in changed)


def exchange(b,c,m):
    """Return bases on the two nine-plus-one forms with identical Gram data."""
    d = len(b)
    left = blockdiag(ninth_to_hyperbolic(b,m),identity(d))
    n = 10*d

    def reorder_copies(order):
        indices = tuple(j*d+i for j in order for i in range(d))
        return transpose(tuple(identity(n)[j] for j in indices))

    gather_c = reorder_copies(tuple(range(8))+(9,8))
    put_b_first = reorder_copies(tuple(range(8))+(9,8))
    right = mm(mm(gather_c,blockdiag(ninth_to_hyperbolic(c,m),identity(d)),m),put_b_first,m)
    return left,right
