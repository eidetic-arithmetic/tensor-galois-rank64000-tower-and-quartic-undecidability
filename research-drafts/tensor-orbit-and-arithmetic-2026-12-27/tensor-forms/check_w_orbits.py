"""Integer polynomial identities, ordered and unordered orbits for Tensor-W."""
from itertools import combinations, product
from math import comb
from random import Random

from w_orbits import image, orbit_cost, separated, triangle

rng = Random(271226)
W = (0,1,1,0,1,0,0,0)

# A sparse polynomial in 19 variables over Z.  Five bits per exponent.
# The last variable is a marker with square zero.  All powers tested are < 30.
MARK = 1 << 90


class P(dict):
    def __add__(self,b):
        r = P(self)
        for i,x in poly(b).items():
            r[i] = r.get(i,0)+x
            if not r[i]:
                del r[i]
        return r

    __radd__ = __add__

    def __neg__(self):
        return P((i,-x) for i,x in self.items())

    def __sub__(self,b):
        return self+(-b)

    def __rsub__(self,b):
        return b+(-self)

    def __mul__(self,b):
        r = P()
        for i,x in self.items():
            for j,y in poly(b).items():
                if i+j>=2*MARK:
                    continue
                r[i+j] = r.get(i+j,0)+x*y
        return P((i,x) for i,x in r.items() if x)

    __rmul__ = __mul__

    def __pow__(self,h):
        assert 0<=h<30
        r = poly(1)
        for _ in range(h):
            r = r*self
        return r

    def marker(self,order):
        return P((i%MARK,x) for i,x in self.items() if i//MARK==order)


def poly(a):
    return a if isinstance(a,P) else P({0:a} if a else {})


def var(i):
    return P({1 << (5*i):1})


def weight(i,k):
    return (i>>(5*k)) & 31


def det(g):
    a,b,c,d = g
    return a*d-b*c


def marked_image(g,w):
    return tuple(x+var(18)*w[0][a]*w[1][b]*w[2][c]
                 for x,(a,b,c) in zip(image(g),product((0,1),repeat=3)))


def replacement(f,z,i):
    """Differentiate a polynomial f in column z along column i."""
    r = P()
    for j,y in f.items():
        for t in (0,2):
            e = weight(j,z+t)
            if e:
                key = j-(1<<(5*(z+t)))+(1<<(5*(i+t)))
                r[key] = r.get(key,0)+e*y
    return P((i,x) for i,x in r.items() if x)


def cleared_derivative(f,g,w):
    co = [(d*p-b*q, a*q-c*p) for (a,b,c,d),(p,q) in zip(g,w)]
    r = P()
    for terms in product((0,1),repeat=3):
        rho = int(sum(terms)>1)
        site = next((i for i,l in enumerate(terms) if l!=rho),0)
        a,b,c = terms
        val = replacement(f,4*site+rho,4*site+terms[site])
        r += val*(co[0][a]*co[1][b]*co[2][c])
    return r


def exact():
    g = [tuple(var(4*i+j) for j in range(4)) for i in range(3)]
    w = [(var(12+2*i),var(13+2*i)) for i in range(3)]
    marked = marked_image(g,w)
    d = det(g[0])*det(g[1])*det(g[2])
    entries = first = zero = cleared = 0
    for h in range(1,5):
        for n in range((10-(3*h-2))//2+1):
            m = n+h-1
            j = 2*m+h
            target = dict(triangle(W,h,n))
            for (u,v),f in triangle(marked,h,n):
                entries += 1
                assert target[u,v]==int(u+v==n)
                f0,f1 = f.marker(0),f.marker(1)
                a,b = separated(g,h,n,u,v)
                assert f0==a+b
                zero += len(f0)
                first += len(f1)
                for i in f1:
                    for l in range(3):
                        assert sum(weight(i,12+2*l+t) for t in range(2))==1
                        c0 = weight(i,4*l)+weight(i,4*l+2)
                        c1 = weight(i,4*l+1)+weight(i,4*l+3)
                        assert c0+c1==j-1
                        assert c0 in {m-1,m,m+h-1,m+h}
                if j<=8:
                    z = d*f1
                    assert z==cleared_derivative(f0,g,w)
                    cleared += len(z)
    print("integer polynomial entries",entries,"two-block coefficients",zero)
    print("singleton coefficients",first,"cleared coefficients through degree 8",cleared)


def partitions(j,b,single,swapped):
    """Yield actual labelled partitions, or one per pair under swap."""
    all_bits = (1<<j)-1
    for x in (range(j) if single else (None,)):
        extra = 1<<x if single else 0
        for positions in combinations([i for i in range(j) if x!=i],b):
            first = sum(1<<i for i in positions)
            second = all_bits ^ first ^ extra
            if not swapped or first<second:
                yield first,second,extra


def slots(mon,j):
    """One ordering with the required multiplicities, then a random shuffle."""
    order = [x for x in range(8) for _ in range(weight(mon,x))]
    assert len(order)==j
    rng.shuffle(order)
    return [sum((x>>s & 1)<<i for i,x in enumerate(order)) for s in (2,1,0)]


def direct():
    letters = tuple(var(i) for i in range(8))
    count = total = nonzero = 0
    for j in (4,6,7,8,9,10):
        single = j%2
        b = j//2
        h = 3 if single else 2
        n = (j-3*h+2)//2
        forms = list(triangle(letters,h,n))
        for swapped in (False,True):
            parts = list(partitions(j,b,single,swapped))
            assert len(parts)==comb(2*b,b)*(j if single else 1)//(1+swapped)
            for prime in (2,3):
                for _ in range(2):
                    cache = {}
                    def entry(site,word,part):
                        l,r,t = ((w&word).bit_count() for w in part)
                        if swapped and l>r:
                            l,r = r,l
                        return cache.setdefault((site,l,r,t),rng.randrange(prime))
                    for _,f in forms:
                        acc = 0
                        count += 1
                        for mon,z in f.items():
                            a,bits,c = slots(mon,j)
                            y = sum(entry(0,a,p)*entry(1,bits,p)*entry(2,c,p)
                                    for p in parts)
                            acc += z*y
                            total += len(parts)
                            nonzero += int(y%prime!=0)
                        assert acc%prime==0
    print("direct equal-block zero tests",count,"ordered slot evaluations",total,
          "nonzero monomial readings",nonzero)


def numeric():
    count = 0
    for p in (2,3,5,17,1009):
        for h in (1,2,3,4,5,8,17,31):
            n = 22
            g = [tuple(rng.randrange(p) for _ in range(4)) for _ in range(3)]
            y = dict(triangle(W,h,n))
            for (u,v),value in triangle(image(g),h,n):
                a,b = separated(g,h,n,u,v)
                assert (value-a-b)%p==0
                assert y[u,v]==int(u+v==n)
                count += 1
    print("larger modular tests",count,"up to power",2*n+3*h-2)
    print("ordered two-block lower bound divided by j 2^j")
    for j in (20,21,100,101,1000,1001,4096,4097):
        print(j,format(orbit_cost(j)/(j<<j),".9f"))


if __name__=="__main__":
    exact()
    direct()
    numeric()
