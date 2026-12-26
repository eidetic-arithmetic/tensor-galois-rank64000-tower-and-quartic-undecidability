"""Finite checks for References after tensor closure. Python 3, no packages."""
from fractions import Fraction
from itertools import product
from math import comb

def rank(a):
    a = [list(map(Fraction, row)) for row in a]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[k] = a[k], a[i]
        for i in range(k + 1, len(a)):
            if a[i][j]:
                r = a[i][j] / a[k][j]
                a[i] = [x-r*y for x, y in zip(a[i], a[k])]
        k += 1
    return k

def compositions(n):
    if not n:
        yield ()
    for d in range(1, n+1):
        for t in compositions(n-d):
            yield (d,)+t

def flags():
    count = 0
    for n in range(3, 14):
        for dims in compositions(n):
            for delta in (-1, 0, 1, 2):
                for q in range((n-delta)//2+1):
                    p = n-delta-q
                    if p > n:
                        continue
                    a = 0
                    cut = False
                    free = []
                    for d in dims:
                        b = n-a-d
                        u, v = (min(d,max(0,p-b)), min(d,max(0,q-a)))
                        if max(u,v)<d:
                            free.append((d,u,v))
                        a += d
                        cut |= (a == q+1)
                    if delta < 2:
                        assert len(free) <= 1
                        assert all(u+v==d-delta for d,u,v in free)
                    else:
                        assert len(free)==1+int(cut)
                        assert all(u+v==d-2+int(cut) for d,u,v in free)
                    count += 1
    return count

def matrices():
    # Both pairing matrices singular. Their sum must be a unit.
    for m in range(3, 34):
        r = m-1
        rows = []
        for omitted in (0,1):
            w = [[int(j==i and j!=omitted) for j in range(r)]
                 +[int(i==omitted)] for i in range(r)]
            assert rank(w)==r and rank([v[:-1] for v in w])==r-1
            assert all(v[omitted]==0 for v in w)
            rows.append(w)
        assert rank([[a+b for a,b in zip(x[:-1],y[:-1])]
                     for x,y in zip(*rows)]) == r
        # AX_i=X_iB on overlapping column pairs
        eqs=[]
        for i,j,k in product(range(m-1),range(m),range(2)):
            row=[0]*(m*m+4)
            row[j*m+i+k]=1
            if j in (i,i+1):
                row[m*m+2*(j-i)+k]=-1
            eqs.append(row)
        if m<=9:
            assert rank(eqs)==m*m+3
    for l in range(1,6):
        assert rank([[2**(2*l-bin(i^j).count('1')) for i in range(2**l)]
                    for j in range(2**l)])==2**l

def signs():
    def hilbert(a,b,p):
        def strip(u):
            i=0
            while u%p==0:
                i+=1
                u//=p
            return i, u
        i,u=strip(a)
        j,v=strip(b)
        if p==2:
            return (-1)**(((u-1)*(v-1)//4+i*(v*v-1)//8+j*(u*u-1)//8)%2)
        def leg(x):
            return 1 if pow(x,(p-1)//2,p)==1 else -1
        return (-1)**(i*j*((p-1)//2))*leg(u)**j*leg(v)**i
    assert hilbert(3,3,3)==-1
    trials=0
    for n,p,c,a in product(range(2,22,2), (2,3,5,7,11,13), range(1,16), range(1,16)):
        # <1,...,1,a> after scaling
        h=hilbert(c,c,p)**comb(n-1,2)*hilbert(c,c*a,p)**(n-1)
        assert h==hilbert(c,(-1)**(n//2)*a,p)
        trials+=1
    return trials

def hidden_determinant():
    """Section 11. Vary both pivot sets independently, including all overlaps."""
    count = 0
    for d in range(2, 8):
        n = d+1
        # Two different triangular bases. The last coordinate is y.
        def column(i, sign):
            return [int(k == i) if k >= i else sign*(i+k+1)
                    for k in range(n)]
        for e, h in product(range(1 << d), repeat=2):
            if h.bit_count() <= e.bit_count():
                continue
            E = [column(i, 1) for i in range(d) if (e >> i) & 1]
            D = [column(i, -1) for i in range(d) if (h >> i) & 1]
            j = next(i for i in range(d) if ((h & ~e) >> i) & 1)
            x = column(j, -1)
            f = [int(k == j) for k in range(n)]
            def apply(v):
                return sum(a*b for a, b in zip(f, v))
            for v in E:
                i = max(k for k, a in enumerate(v) if a)
                if i > j:
                    f[i] = -apply(v)
            assert x in D and apply(x) == 1 and not f[-1]
            assert all(apply(v) == 0 for v in E)
            assert all(x[i]*f[k] == 0 for i in range(n) for k in range(i))
            # The projector fixes x, kills E and has exactly one diagonal 1.
            assert [a*b for a, b in zip(x, f)] == [int(i == j) for i in range(n)]
            mu0 = [2*(d-i-1) for i in range(d)]
            mu1 = [2*(d-i) for i in range(d)]
            assert sum(mu1) == d*(d+1) == sum(mu0)+2*d
            assert mu1[j] == mu0[j]+2 and mu0[j] % 2 == 0
            count += 1
    return count

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print('Flag and list configurations:', flags())
    matrices()
    print('Pairing matrices m=3..33, two-column equations m=3..9, trace Gram l=1..5 passed')
    print('Local scaling identities:', signs())
    print('Flag witness pivot pairs:', hidden_determinant())
