"""Polynomial tests and finite two-block bounds for Tensor-W.

The polynomial routines work with ordinary numbers, or over any commutative
ring with +, -, *, powers and integer constants.  Site order is A, B, C.
"""
from math import comb


def covariants(t):
    a,b,c,d,x,y,z,w = t
    fa,fb,fc = a*d-b*c, a*y-b*x, a*z-c*x
    j,ha = a*w+d*x-b*z-c*y, x*w-y*z
    disc = j*j-4*fa*ha
    p,e = fa*fb*fc,j*fb*fc
    i,ip = a*j-2*x*fa,2*a*ha-x*j
    r = (x,a*a*ha-x*x*fa)
    q = (ip,disc*a*x-e)
    return fa,fb,disc,i,p,r,q


def pair(t,h):
    assert h>=1
    fa,fb,disc,i,p,r,q = covariants(t)
    for _ in range(h-1):
        r = r[1], i*r[1]+p*r[0]
        q = q[1], i*q[1]+p*q[0]
    return fa,fb,disc,r[0],q[0]


def triangle(t,h,n):
    """Prescribed entries only. Degree 2n+3h-2."""
    fa,fb,disc,r,q = pair(t,h)
    for u in range(n+1):
        for v in range(n+1-u):
            d = n-u-v
            value = (-1)**n * fa**u * fb**v * disc**(d//2)
            yield (u,v), value * (q if d%2 else r)


def separated(g,h,n,u,v):
    """Full-square extension in matrix variables. Return both orientations."""
    m = n+h-1
    da,db,dc = (a*d-b*c for a,b,c,d in g)
    za,zb = (a*b for a,b,c,d in g[:2])
    a,b,c = g
    base = ((-1)**n * da**(m-u)*za**u * db**(m-v)*zb**v * dc**m)
    def word(i):
        return (a[i]*b[i]*c[i])**(h-1) * a[i+2]*b[i]*c[i]
    return base*word(0), (-1)**((h-1+n-u-v)%2)*base*word(1)


def image(g):
    a,b,c = g
    return tuple(a[i]*b[j]*c[k]+a[i+1]*b[j+1]*c[k+1]
                 for i in (0,2) for j in (0,2) for k in (0,2))


def orbit_cost(j):
    """Rigorous lower bound in the ordered two-block model only."""
    return sum(comb(j,(j-h)//2)*((j-3*h)//2+2)
               for h in range(1 if j%2 else 2, (j+2)//3+1,2))


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("power",type=int)
    args = parser.parse_args()
    if args.power <= 0:
        parser.error("Use at least one copy")
    j = args.power
    b = orbit_cost(j)
    print("power",j,"two-block lower bound",b,"ratio to j 2^j",b/(j<<j))
