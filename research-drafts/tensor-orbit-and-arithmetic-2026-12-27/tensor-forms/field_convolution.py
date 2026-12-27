"""Subset convolution over a monogenic Q-algebra, using reciprocal samples.

A polynomial is a tuple of rational coefficients from constant to leading.
The univariate part of the construction takes a finite set of samples x
at which g(x)/g(-x) is a nonzero rational square. The formulas below use
both x and -x but charge only one rank-one product for the pair.
"""
from fractions import Fraction as Q
from math import comb, isqrt, prod
from subset_cubes import interpolate, gamma


def evaluate(g,x):
    y = Q(0)
    for c in reversed(g):
        y = x*y+c
    return y


def mul(a,b):
    c = [Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tuple(c)


def mod(g,a):
    if g[-1]!=1:
        raise ValueError("Use a monic defining polynomial")
    d = len(g)-1
    c = list(a)+[0]*d
    for i in range(len(c)-1,d-1,-1):
        for j,y in enumerate(g[:-1]):
            c[i-d+j] -= c[i]*y
    return tuple(c[:d])


def times(g,x,y):
    return mod(g,mul(x,y))


def root(u):
    if u<=0:
        raise ValueError("Need a nonzero square")
    s = Q(isqrt(u.numerator),isqrt(u.denominator))
    if s*s!=u:
        raise ValueError("Not a rational square")
    return s


def solve(a,b):
    n = len(a)
    z = [[Q(v) for v in row]+[Q(w)] for row,w in zip(a,b)]
    for i in range(n):
        p = next((k for k in range(i,n) if z[k][i]),None)
        if p is None:
            raise ValueError("Degenerate pairing")
        z[i],z[p] = z[p],z[i]
        z[i] = [t/z[i][i] for t in z[i]]
        for k in range(n):
            if k!=i:
                z[k] = [x-z[k][i]*y for x,y in zip(z[k],z[i])]
    return tuple(row[-1] for row in z)


def sample_data(g,j,m,samples,target=None):
    d = len(g)-1
    q = (j+m)//3
    if not (g[-1]==1 and d>=1 and 3*q==j+m and m>j//2 and j>0):
        raise ValueError("Need monic g, j>=1, integer q and m>j/2")
    xs = [Q(x) for x in samples]
    grid = xs+[-x for x in xs]
    if len(set(grid))!=len(grid) or len(grid)<d*(m+1)-1:
        raise ValueError("Need more distinct nonzero pairs")
    def weight(x):
        return (evaluate(g,-x)**(m-1)/evaluate(g,x)
                /prod(x-v for v in grid if v!=x))
    w = [weight(x) for x in grid]
    u = [evaluate(g,x)/evaluate(g,-x) for x in grid]
    if target is not None:
        if len(grid)<d*(m+3)-3 or len(target)!=d:
            raise ValueError("Need a reading of length d and more pairs for calibration")
        mat = [[sum(a*x**(i+2*l) for a,x in zip(w,grid)) for l in range(d)]
               for i in range(d)]
        adjust = solve(mat,target)
        w = [a*evaluate(adjust,x*x) for x,a in zip(grid,w)]
    main = []
    for x,a,t in zip(xs,w,u):
        z = root(t)
        f = [tuple(z**i*x**b-t**q/z**i*(-x)**b for b in range(d)) for i in range(j+1)]
        main.append((a/z**j,f))
    def moment(t):
        return [sum(a*v**t*x**b for a,v,x in zip(w,u,grid))
                for b in range(3*d-2)]
    mom = [moment(t) for t in range(j+m-q+1)]
    assert all(not any(p) for p in mom[1:m])
    pairing = [row[:] for row in (mom[0][i:i+d] for i in range(d))]
    solve(pairing,[1]+[0]*(d-1))
    return q,main,mom,pairing


def profiles(g,j,m,samples,target=None):
    """Table of weighted rank-one terms by mask size and the output pairing.

    A profile f has f[a][r] as coefficient of input x^r at a set of size a.
    Multiply by the sign character of the mask to get the linear form.
    """
    d = len(g)-1
    q,main,mom,pairing = sample_data(g,j,m,samples,target)
    table = [[(w*(-1)**b/2**j,f,f,f) for w,f in main] for b in range(j+1)]
    if q>j:
        return table,pairing
    # Evaluate each moment on the interpolation basis for auxiliary degree.
    for y,ell in interpolate(3*d-3):
        vals = [sum(a*t for a,t in zip(row,ell)) for row in mom]
        vec = tuple(y**t for t in range(d))
        opposite = tuple((-y)**t for t in range(d))
        for lam,lag in interpolate(3*j):
            f = [tuple(lam**a*c for c in vec) for a in range(j+1)]
            z = [tuple(lam**a*c for c in opposite) for a in range(j+1)]
            h = f[::-1]
            for b in range(j-q+1):
                def price(off):
                    return sum((-1)**(b+1)*gamma(j,r,b)*lag[2*r]*vals[j-r+off]
                               for r in range(b,j-q+1))
                common,single = price(0),price(m-q)
                if common!=single:
                    table[b].append((common-single,h,h,h))
                if single:
                    for sign in (1,-1):
                        vecsum = [tuple(a+sign*c for a,c in zip(p,r)) for p,r in zip(z,h)]
                        table[b].append((sign*single/2,vecsum,vecsum,vecsum))
    return table,pairing


def dot(x,f):
    return sum(a*b for a,b in zip(x,f))


def convolve(algorithm,left,right):
    """Literal multiplication for the rational demonstration."""
    table,pairing = algorithm
    d = len(pairing)
    j = len(table)-1
    size = 1<<j
    if len(left)!=size or len(right)!=size:
        raise ValueError("Length must be 2^j")
    out = [[Q(0)]*d for _ in range(size)]
    for mask in range(size):
        sign = [(-1)**((x&mask).bit_count()) for x in range(size)]
        def read(v,a):
            return sum(s*dot(x,v[i.bit_count()]) for i,(x,s) in enumerate(zip(a,sign)))
        for w,f,g,h in table[mask.bit_count()]:
            value = w*read(f,left)*read(g,right)
            for i,s in enumerate(sign):
                for b,x in enumerate(h[i.bit_count()]):
                    out[size-1-i][b] += s*value*x
    return [solve(pairing,row) for row in out]


def direct(g,left,right):
    size = len(left)
    out = [[0]*(len(g)-1) for _ in range(size)]
    for s in range(size):
        a = s
        while True:
            for i,c in enumerate(times(g,left[a],right[s-a])):
                out[s][i] += c
            if not a:
                break
            a = (a-1)&s
    return list(map(tuple,out))


def cover_weights(g,j,b,points,outer,inner):
    """Cover formula for monic g. Use the top-coefficient pairing."""
    d = len(g)-1
    degree = d*(3*b-j)+3*(d-1)
    if b<(j+1)//2 or b>j:
        raise ValueError("Threshold out of range")
    def val(z):
        result = 0
        for c in reversed(g):
            result = z*result+c
        return result
    small = [(mod(g,l)[-1]/val(z)**j,val(z),z)
             for z,l in interpolate(degree,points)]
    # The mod helper must keep all operations in the coefficient field.
    large = []
    for y,ell in interpolate(3*(d-1),inner):
        def read(z):
            return sum(v*z**i for i,v in enumerate(ell))
        moments = [sum(w*lam**i*read(z) for w,lam,z in small)
                   for i in range(3*b+1)]
        for x,row in interpolate(3*j,outer):
            w = dot(moments,row)
            if w:
                large.append((w,x,y))
    return small,large


def quadratic():
    """Presentation of Q(sqrt(2)), with twelve distinct opposite pairs."""
    g = (Q(31,9),Q(-14,3),Q(1))
    pairs = [(4,1),(2,3),(15,4),(5,6),(31,6),(104,9),(62,15),(11,30),
             (310,33),(31,36),(31,104),(124,135)]
    return g,[Q(a,b) for a,b in pairs]


def upper(d,j,m,calibrated=False):
    q = (j+m)//3
    if j<1 or m<=j//2 or 3*q!=j+m:
        raise ValueError("Inadmissible j,m")
    pairs = d*(m+1)//2 + (d-1 if calibrated else 0)
    return ((pairs << j) + 3*(3*j+1)*(3*d-2)*sum(comb(j,b) for b in range(j-q+1)))


if __name__=="__main__":
    g,samples = quadratic()
    j,m = 5,4
    table,pairing = profiles(g,j,m,samples[:6],target=(Q(2),Q(14,3)))
    print("Q(sqrt(2)), j=5, m=4")
    print("uncompressed products",sum(comb(j,b)*len(ch) for b,ch in enumerate(table)))
    print("Frobenius pairing used for output",pairing)
