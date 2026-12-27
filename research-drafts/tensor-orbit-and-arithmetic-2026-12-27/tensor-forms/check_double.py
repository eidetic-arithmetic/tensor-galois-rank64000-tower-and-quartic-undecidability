"""Characteristic-two certificates and integral lifts, Tensor-Cubes."""
from itertools import product
from math import comb

from check_w_orbits import W, var, poly
from cover_cubes import nodes, cubes
from curve_functionals import Field
from w_orbits import image


def lifted(t,h,e,f):
    a,b,c,d,x,y,z,w = t
    fa,ha,fb,hb,fc = a*d-b*c,x*w-y*z,a*y-b*x,c*w-d*z,a*z-c*x
    j = a*w+d*x-b*z-c*y
    i,p = a*j-2*x*fa,fa*fb*fc
    r = t[4*e+2*f]
    rr = ((a*i,a*a*hb-c*c*fb),(a*a*ha-x*x*fa,a*c*ha-z*x*fa))[e][f]
    for _ in range(1,h):
        r,rr = rr,i*rr+p*r
    return fa,fb,j,r


def mod2(p):
    return {i for i,c in poly(p).items() if c%2}


def test_lifts():
    g = [tuple(var(4*i+l) for l in range(4)) for i in range(3)]
    a,b,c = g
    da,db,dc = (p*s-q*r for p,q,r,s in g)
    det = da*db*dc
    za,zb = a[0]*a[1],b[0]*b[1]
    cases = terms = 0
    for h,e,f in product(range(1,6),(0,1),(0,1)):
        fa,fb,j,rh = lifted(image(g),h,e,f)
        pa,pb,pj,pr = lifted(W,h,e,f)
        def part(k):
            return a[k]**(h-1)*a[k+2*e]*b[k]**(h-1)*b[k+2*f]*c[k]**h
        assert rh==det**(h-1)*(part(0)+(-1)**(h-1)*part(1))
        assert pr==int(e+f==1)
        for n in range(4):
            l = n+h-1
            for u in range(n+1):
                for v in range(n-u+1):
                    t = n-u-v
                    assert (pa**u*pb**v*pj**t*pr)%2==int(t==0 and e+f==1)
                    left = fa**u*fb**v*j**t*rh
                    right = (da**(l-u)*za**u*db**(l-v)*zb**v*dc**l*(part(0)+part(1)))
                    assert mod2(left)==mod2(right)
                    cases += 1
                    terms += len(mod2(left))
    print("20 signed integral pullbacks",cases,"block entries",terms,"binary coefficients")


# Wrap the exact field implementation used by Tensor-Symmetry.
K = Field(8)


def elt(a):
    return a.i if isinstance(a,Binary) else a%2


class Binary:
    def __init__(self,i):
        self.i = i

    def __hash__(self):
        return hash(self.i)

    def __bool__(self):
        return self.i!=0

    def __eq__(self,b):
        return self.i==(b.i if isinstance(b,Binary) else b)

    def __neg__(self):
        return self

    def __add__(self,b):
        return field[self.i^elt(b)]

    __radd__ = __add__
    __sub__ = __add__
    __rsub__ = __add__

    def __mul__(self,b):
        return field[K.M[self.i][elt(b)]]

    __rmul__ = __mul__

    def __truediv__(self,b):
        return self*field[K.iv[elt(b)]]

    def __rtruediv__(self,b):
        return b*field[K.iv[self.i]]

    def __pow__(self,n):
        return field[K.powers[self.i][n]]


field = tuple(Binary(i) for i in range(64))


def check_cover():
    for j in (5,10,15,20):
        b = (j+1)//2+1
        small,large = nodes(j,b,field[1:3*j+2])
        # For a triple with union of size a, every d=a,...,3a is possible.
        reads = [[sum(w*z**d for w,z in row) for d in range(3*j+1)]
                 for row in (small,large)]
        count = 0
        for a in range(j+1):
            for d in range(a,3*a+1):
                y = sum(comb(j-a,s-a)*reads[int(s>b)][d] for s in range(a,j+1))
                assert y==int(a==d==j)
                count += 1
        print("GF(64) covering",j,b,count,"union and total sizes")
    j,b = 4,2
    data = list(cubes(j,b,field[1:3*j+2]))
    for x,y,z in product(range(1<<j),repeat=3):
        r = sum(w*t[x]*t[y]*t[z] for w,t in data)
        assert r==int((x|y|z)==15 and not (x&y|x&z|y&z))
    print("GF(64) literal covering",len(data),"terms",8**j,"ordered entries")


def span():
    from itertools import combinations_with_replacement
    def rank(q,d):
        subfield = [a for a in range(64) if K.powers[a][q]==a]
        assert len(subfield)==q
        cols = list(combinations_with_replacement(range(d),3))
        basis = {}
        for vec in product(subfield,repeat=d):
            w = [K.M[K.M[vec[i]][vec[j]]][vec[l]] for i,j,l in cols]
            for i,x in enumerate(w):
                if not x:
                    continue
                if i not in basis:
                    basis[i] = [K.M[K.iv[x]][y] for y in w]
                    break
                w = [y^K.M[x][z] for y,z in zip(w,basis[i])]
        return len(basis)
    for d in (2,3,4,5):
        x,y = rank(2,d),rank(4,d)
        assert y==comb(d+2,3) and x<y
        print("dimension",d,"cube spans GF(2), GF(4)",x,y)


if __name__=="__main__":
    test_lifts()
    check_cover()
    span()
