"""Formal inverse, ordered orbit tests, averaging and exact finite bounds."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import defaultdict

from stability import coordinate, cost, inverse, terms
from check_double import lifted
from check_w_orbits import W, var
from w_orbits import image, pair
from w_orbits import orbit_cost


def compose_check(h,i,deg):
    """Independent substitution via expansion of actual exponent triples."""
    z = {}
    for t in range(2):
        factors = [h[s][t+2*((i>>(2-s))&1)] for s in range(3)]
        tables = [defaultdict(list) for _ in range(3)]
        for f,table in zip(factors,tables):
            for a,x in f.items():
                table[sum(a>>(8*l)&255 for l in range(8))].append((a,x))
        for orders in product(*tables):
            if sum(orders)>deg:
                continue
            for (a,x),(b,y),(c,w) in product(*(f[s] for f,s in zip(tables,orders))):
                k = a+b+c
                z[k] = z.get(k,0)+x*y*w
    return {k:v for k,v in z.items() if v}


def check_inverse():
    d = 7
    h = inverse(d)
    for i in range(8):
        assert compose_check(h,i,d)==coordinate(i)
    print("integer inverse degree",d,"matrix terms",sum(len(p) for g in h for p in g),
          "classes of monomials per output",comb(8+d,d))


def polynomial(t,h,n,u,v,w,double=False):
    tail = n-u-v-w
    a,b,c,y,x,d,z,f = t
    fc = a*z-c*x
    if double:
        e,g = double
        fa,fb,j,rh = lifted(t,h,e,g)
        return fa**u*fb**v*fc**w*j**tail*rh
    fa,fb,delta,r,q = pair(t,h)
    return (-1)**n*fa**u*fb**v*fc**w*delta**(tail//2)*(q if tail%2 else r)


def test_w():
    g = [tuple(var(4*i+l) for l in range(4)) for i in range(3)]
    a,b,c = g
    da,db,dc = (p*s-q*r for p,q,r,s in g)
    za,zb,zc = a[0]*a[1],b[0]*b[1],c[0]*c[1]
    num = total = 0
    for h in range(1,4):
        for n in (1,2,3):
            m = n+h-1
            for u,v,w in product(range(n+1),repeat=3):
                if u+v+w>n:
                    continue
                x = da**(m-u)*za**u*db**(m-v)*zb**v*dc**(m-w)*zc**w
                for t in (False,(0,0),(0,1),(1,0),(1,1)):
                    f = polynomial(image(g),h,n,u,v,w,t)
                    val = polynomial(W,h,n,u,v,w,t)
                    e,l = t or (1,0)
                    def part(i):
                        return (a[i]*b[i]*c[i])**(h-1)*a[2*e+i]*b[2*l+i]*c[i]
                    if not t:
                        y = (-1)**n*x*(part(0)+(-1)**(h-1+n-u-v-w)*part(1))
                        assert f==y and val==int(u+v+w==n)
                    else:
                        y = x*(part(0)+part(1))
                        assert all(k%2==0 for k in (f-y).values())
                        assert val%2==int(u+v+w==n and e+l==1)
                    num += 1
                    total += len(f)
    print("three varying indices",num,"entries",total,"coefficients before reduction")


def average():
    cases = 0
    for q in (2,3,5):
        for d in range(1,4):
            vec = list(product(range(q),repeat=d))[1:]
            for a in vec:
                ok = sum(sum(k*l for k,l in zip(a,y))%q!=0 for y in vec)
                assert ok==(q-1)*q**(d-1)
                cases += len(vec)
        for n in range(55):
            j = 2*n+1
            tau = 2 if q==2 else 1
            val = max(Q(sum(tau*(n+1-s)*q**s for s in range(d)),q**(d-1))
                      for d in range(1,n+2))
            assert terms(j,1,q)==-(-val.numerator//val.denominator)
    print("averaging evaluations",cases,"optimized window checks",165)


def table():
    print("ordered two-block bounds divided by j 2^j")
    print("j       F2        F4        F3        F5        char2     char0")
    for j in (31,100,511,1024,2049):
        assert cost(j)==orbit_cost(j)
        print(j,*[format(cost(j,p)/(j<<j),".7f") for p in (2,4,3,5,-2,0)])


if __name__=="__main__":
    check_inverse()
    test_w()
    average()
    table()
