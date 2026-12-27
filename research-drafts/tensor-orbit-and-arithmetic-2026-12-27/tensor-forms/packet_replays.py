"""Exact finite diagrams, root-list moments, and odd Weyl comparison data."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import gcd

from sympy import Matrix, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


@dataclass(frozen=True)
class Diagram:
    """Finite vertex sets and maps (source, target, image table)."""

    sets: tuple
    maps: tuple

    def components(self):
        nodes = {(i,x) for i,alphabet in enumerate(self.sets) for x in alphabet}
        adjacency = {point: [] for point in nodes}
        for i,j,table in self.maps:
            for x,y in table.items():
                adjacency[i,x].append((j,y))
                adjacency[j,y].append((i,x))
        for i,alphabet in enumerate(self.sets):
            for x in alphabet:
                point = (i,x)
                if point not in nodes:
                    continue
                queue = [point]
                nodes.remove(point)
                for point in queue:
                    for target in adjacency[point]:
                        if target in nodes:
                            nodes.remove(target)
                            queue.append(target)
                points = set(queue)
                sets = tuple(tuple(a for a in row if (k,a) in points)
                             for k,row in enumerate(self.sets))
                maps = tuple((s,t,{a:table[a] for a in sets[s]})
                             for s,t,table in self.maps)
                yield Diagram(sets,maps)

    def times(self,other):
        if len(self.sets)!=len(other.sets) or len(self.maps)!=len(other.maps):
            raise ValueError("diagrams must use the same base graph")
        sets = tuple(tuple(product(a,b)) for a,b in zip(self.sets,other.sets))
        maps = []
        for (i,j,f),(s,t,g) in zip(self.maps,other.maps):
            if (i,j)!=(s,t):
                raise ValueError("diagrams must use the same base graph")
            maps.append((i,j,{(x,y):(f[x],g[y]) for x,y in sets[i]}))
        return Diagram(sets,tuple(maps))

    def degree(self):
        """Generator of compatible integer degrees, from the saturated kernel."""
        points = tuple((i,x) for i,row in enumerate(self.sets) for x in row)
        index = {p:k for k,p in enumerate(points)}
        rows = []
        for i,j,f in self.maps:
            for y in self.sets[j]:
                row = [0]*len(points)
                row[index[j,y]] -= 1
                for x in self.sets[i]:
                    if f[x]==y:
                        row[index[i,x]] += 1
                rows.append(row)
        if not points or not self.sets[0]:
            return 0
        if not rows:
            return 1
        domain = DomainMatrix.from_Matrix(Matrix(rows)).convert_to(ZZ)
        diagonal,_,right = smith_normal_decomp(domain)
        rank = sum(a!=0 for a in diagonal.to_Matrix().diagonal())
        basis = right.to_Matrix()
        return gcd(*(sum(int(basis[index[0,x],j]) for x in self.sets[0])
                     for j in range(rank,len(points))))

    def compatible(self,vector):
        for i,j,f in self.maps:
            out = Counter()
            for x in self.sets[i]:
                out[f[x]] += vector[i][x]
            if any(out[y]!=vector[j][y] for y in self.sets[j]):
                return False
        return True


@dataclass(frozen=True)
class Eisenstein:
    """a+b*omega in Q(omega), with omega a primitive cube root."""

    a: int | Fraction = 0
    b: int | Fraction = 0

    @staticmethod
    def lift(x):
        return x if isinstance(x,Eisenstein) else Eisenstein(x)

    def __add__(self,other):
        other = self.lift(other)
        return Eisenstein(self.a+other.a,self.b+other.b)

    __radd__ = __add__

    def __neg__(self):
        return Eisenstein(-self.a,-self.b)

    def __sub__(self,other):
        return self + -self.lift(other)

    def __mul__(self,other):
        other = self.lift(other)
        return Eisenstein(self.a*other.a-self.b*other.b,
                          self.a*other.b+self.b*other.a-self.b*other.b)

    __rmul__ = __mul__

    def __truediv__(self,other):
        other = self.lift(other)
        a = self * other.conj()
        n = other.norm()
        return Eisenstein(Fraction(a.a,n),Fraction(a.b,n))

    def conj(self):
        return Eisenstein(self.a-self.b,-self.b)

    def norm(self):
        return self.a*self.a-self.a*self.b+self.b*self.b

    def __bool__(self):
        return bool(self.a or self.b)


ZERO = Eisenstein()
ONE = Eisenstein(1)
ROOT3 = (ONE,Eisenstein(0,1),Eisenstein(-1,-1))
ROOT6 = (ONE,Eisenstein(1,1),ROOT3[1],-ONE,ROOT3[2],Eisenstein(0,-1))


def roots(m):
    return {2:(ONE,-ONE),3:ROOT3,6:ROOT6}[m]


def tester(m,degree):
    """Universal list D at one vertex, as exponent vectors modulo m."""
    powers = roots(m)
    units = tuple(j for j in range(m) if gcd(j,m)==1)
    out = {}
    for x in product(range(m),repeat=degree):
        trace = sum((powers[j*sum(x)%m] for j in units),ZERO)
        assert trace.b==0
        out[x] = m+1+int(trace.a)
    return out


def moment(m,table,powers):
    omega = roots(m)
    return sum((count*omega[sum(a*b for a,b in zip(x,powers))%m]
                for x,count in table.items()),ZERO)


def list_product(m,left,right):
    table = Counter()
    for a,x in left.items():
        for b,y in right.items():
            table[tuple((u+v)%m for u,v in zip(a,b))] += x*y
    return dict(table)


def add(a,b,p=3):
    return tuple((x+y)%p for x,y in zip(a,b))


def scale(a,k,p=3):
    return tuple(x*k%p for x in a)


def dot(a,b,p=3):
    return sum(x*y for x,y in zip(a,b))%p


def pairing(s,t):
    u,chi = s
    v,psi = t
    return (dot(psi,u)-dot(chi,v))%3


def sadd(s,t):
    return add(s[0],t[0]),add(s[1],t[1])


def sscale(s,k):
    return scale(s[0],k),scale(s[1],k)


def move(function,linear,translation):
    """Return x -> f(Tx+t), using a matrix over F3."""
    points = tuple(product(range(3),repeat=len(translation)))
    return {x: function.get(add(tuple(dot(r,x) for r in linear),translation),ZERO)
            for x in points}


def characteristic(function):
    """Exact normalized Weyl characteristic function over an elementary 3-group."""
    n = len(next(iter(function)))
    points = tuple(product(range(3),repeat=n))
    norm = sum(g.norm() for g in function.values())
    if not norm:
        raise ValueError("a Weyl characteristic needs a nonzero function")
    out = {}
    for u in points:
        shifted = [(add(x,scale(u,2)),f.conj()*function.get(add(x,u),ZERO))
                   for x,f in function.items() if f and function.get(add(x,u),ZERO)]
        for chi in points:
            out[u,chi] = sum((a*ROOT3[dot(chi,x)] for x,a in shifted),ZERO)/norm
    return out


def subgroup_generated(vectors,zero,addition=sadd):
    found = {zero}
    for x in vectors:
        if x not in found:
            found = {addition(y,sscale(x,k)) for y in found for k in range(3)}
    return frozenset(found)


@dataclass(frozen=True)
class Quotient:
    characteristic: dict
    stabilizer: frozenset
    orthogonal: frozenset
    classes: dict
    values: dict
    translation: tuple

    def add(self,a,b):
        return self.classes[sadd(a,b)]

    @property
    def zero(self):
        z = (0,)*len(self.translation)
        return self.classes[z,z]


def apply_weyl(function,u,chi):
    return {x: ROOT3[dot(chi,add(x,scale(u,2)))] * function.get(add(x,u),ZERO)
            for x in product(range(3),repeat=len(u))}


def weyl_quotient(function):
    raw = characteristic(function)
    K = frozenset(s for s,z in raw.items() if z.norm()==1)
    points = tuple(product(range(3),repeat=len(next(iter(function)))))
    translation = next((t for t in points if all(raw[s]==ROOT3[dot(s[1],t)] for s in K)),None)
    if translation is None:
        raise ValueError("a pure translation acts nontrivially on the Weyl line")
    assert all(pairing(s,t)==0 and raw[sadd(s,t)]==raw[s]*raw[t] for s,t in product(K,repeat=2))
    normalized = {s:z*ROOT3[-dot(s[1],translation)%3] for s,z in raw.items()}
    L = frozenset(s for s in normalized if all(not pairing(s,k) for k in K))
    classes = {s:min(sadd(s,k) for k in K) for s in L}
    values = {s:normalized[s] for s in set(classes.values())}
    zero = (0,)*len(translation)
    assert all(z==ONE for s,z in normalized.items() if s in K)
    assert all(not z for s,z in normalized.items() if s not in L)
    assert all(normalized[s]==values[classes[s]] for s in L)
    assert subgroup_generated((s for s,z in normalized.items() if z),(zero,zero)) == L
    return Quotient(normalized,K,L,classes,values,translation)


def quotient_splits(quotient):
    """Find all nondegenerate 2-plane factors in a quotient of order at most 81."""
    if len(quotient.values)>81:
        raise ValueError("exhaustive split check limited to order 81")
    tested = set()
    splits = []
    for u,v in combinations(sorted(quotient.values),2):
        if not pairing(u,v):
            continue
        plane = frozenset(quotient.classes[sadd(sscale(u,i),sscale(v,j))]
                          for i,j in product(range(3),repeat=2))
        if plane in tested:
            continue
        tested.add(plane)
        opposite = frozenset(s for s in quotient.values
                             if not pairing(u,s) and not pairing(v,s))
        if opposite=={quotient.zero}:
            continue
        if all(quotient.values[quotient.add(a,b)] == quotient.values[a]*quotient.values[b]
               for a,b in product(plane,opposite)):
            splits.append((plane,opposite))
    return tuple(splits)


def product_function(left,right):
    return {x+y:a*b for x,a in left.items() for y,b in right.items()}


def matrix_product(left,right):
    return tuple(tuple(dot(row,col) for col in zip(*right)) for row in left)


def matrix_sum(left,right):
    return tuple(add(a,b) for a,b in zip(left,right))


def apply_matrix(matrix,vector):
    return tuple(dot(row,vector) for row in matrix)


def feedback(alpha,beta,gamma,delta,t_b,t_w,bound):
    """The two block-polynomial formulas of the routing argument."""
    u,h = alpha,t_b
    transfer,shift = gamma,t_w
    for _ in range(bound):
        u = matrix_sum(u,matrix_product(beta,transfer))
        h = add(h,apply_matrix(beta,shift))
        transfer = matrix_product(delta,transfer)
        shift = apply_matrix(delta,shift)
    return u,h
