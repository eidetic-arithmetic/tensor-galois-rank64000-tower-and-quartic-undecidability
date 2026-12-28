"""Exact coordinate check for Individual-Swaps.tex, Section 5.2.
Run with --write to regenerate Individual-6810.csv, or without to check.
Adapted from concise_swaps.py, with different generators and ranks.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import csv
import sys


# Elements of Q(sqrt(5), sqrt(29)) in order 1, sqrt(5), sqrt(29), sqrt(145).
one = (1,0,0,0)
def mul(x, y):
    z = [0]*4
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i^j] += a*b*(5 if i&j&1 else 1)*(29 if i&j&2 else 1)
    return tuple(z)


def embedding_rows(*blocks):
    # Block 2 denotes the first quadratic subfield.
    out = []
    for n in blocks:
        offset = len(out)
        for i in range(n):
            a = (-1)**(i//2 if n==4 else i)
            b = (-1)**(i%2)
            row = [1,a,b,a*b]
            out.append({offset+j:tuple(row[j] if k==j else 0 for k in range(4))
                        for j in range(n)})
    return out


def split():
    # Both tensors scaled by 2. Y uses J L J^{-1} and J J^t / 2.
    out = {}
    def scalar(n):
        return (n,0,0,0)
    for t in range(2):
        for a in range(2):
            out[0,2*a,a,t] = scalar(4 if t else 2)
            out[1,2*a+1,a,t] = scalar(1 if t else 2)
        for i in range(4):
            a = i//2
            out[2+i,4+(i^1),1-a,t] = scalar(2)
            e,f = (-1)**a,(-1)**(i%2)
            L = [[(2,2*e,2*f,0),scalar(2)],[(0,2*e,0,0),(0,0,2*f,0)]]
            if t:
                L = [[(0,0,2*f,0),(0,4*e,0,0)],[one,(2,2*e,2*f,0)]]
            for j in range(2):
                k = 2+i+4*j
                out[j,4+i,k,t] = scalar(2)
                for r in range(2):
                    out[2+i,2*a+r,k,t] = L[r][j]
    return out


def rational():
    rows = [embedding_rows(1,1,4), embedding_rows(2,2,4), embedding_rows(2,4,4)]
    rows[1] = [rows[1][i] for i in [0,2,1,3,4,5,6,7]]
    acc = defaultdict(lambda: [0,0,0,0])
    for (a,b,c,t), v in split().items():
        for (i,x),(j,y),(k,z) in product(rows[0][a].items(),rows[1][b].items(),rows[2][c].items()):
            u = mul(v, mul(x, mul(y,z)))
            dst = acc[i,j,k,t]
            for l in range(4):
                dst[l] += u[l]
    assert all(not any(v[1:]) for v in acc.values())
    return {key:v[0] for key,v in acc.items() if v[0]}, rows


def rank(rows, p=59):
    piv = {}
    for row in rows:
        r = {k:v%p for k,v in row.items() if v%p}
        while r:
            j = min(r)
            if j not in piv:
                piv[j] = {k:(v*pow(r[j],-1,p))%p for k,v in r.items()}
                break
            x = r[j]
            for k,v in piv[j].items():
                c = (r.get(k,0)-x*v)%p
                if c:
                    r[k] = c
                else:
                    r.pop(k,None)
    return len(piv)


def sample(data, rows):
    p = 59
    assert 8**2%p==5 and 18**2%p==29
    def red(x):
        return sum(i*j for i,j in zip(x,[1,8,18,144]))%p
    dims = (6,8,10)
    flat = [defaultdict(dict) for _ in dims]
    lie = defaultdict(dict)
    for key,v in data.items():
        for j,n in enumerate(dims):
            flat[j][key[j]][key[:j]+key[j+1:]] = v
            for i in range(n):
                lie[key[:j]+(i,)+key[j+1:]][j,key[j],i] = v
    assert tuple(rank(m.values()) for m in flat)==dims
    print("Rational entries",len(data),"joint supports",dims,"Lie rank",rank(lie.values()))
    assert rank(lie.values()) == 195
    for member in range(2):
        single = {k:v for k,v in data.items() if k[-1]==member}
        flat = [defaultdict(dict) for _ in dims]
        lie = defaultdict(dict)
        for key,v in single.items():
            for j,n in enumerate(dims):
                flat[j][key[j]][key[:j]+key[j+1:]] = v
                for i in range(n):
                    lie[key[:j]+(i,)+key[j+1:]][j,key[j],i] = v
        assert tuple(rank(m.values()) for m in flat)==dims
        assert rank(lie.values()) == 195
        print("Member",member+1,"entries",len(single),"supports",dims,"Lie rank 195")
    # Check the return to the split table at both choices of both roots.
    for sa,sb in product([1,-1],repeat=2):
        def rv(x):
            return red((x[0],sa*x[1],sb*x[2],sa*sb*x[3]))
        back = defaultdict(int)
        for (i,j,k,t),v in data.items():
            factors = []
            for b,m in zip((i,j,k),rows):
                active = [(l,rv(row[b])) for l,row in enumerate(m) if b in row]
                factors.append([(l,pow(len(active)*u,-1,p)) for l,u in active])
            for (a,x),(b,y),(c,z) in product(*factors):
                back[a,b,c,t] += x*y*z*v
        assert {k:v%p for k,v in back.items() if v%p}=={k:rv(v) for k,v in split().items() if rv(v)}
    # Check interchange as equality in the span of the ten columns.
    t = {k:red(v) for k,v in split().items()}
    for x,y,z in product([1,2,7,11],repeat=3):
        h = [x,y,z,4*pow(x*y*z,-1,p)%p]
        lam = [1,x*y*pow(2,-1,p)%p]
        A = [(1,1),(0,2)]+[(2+i,h[i]) for i in range(4)]
        B = [(2*a+1-j,lam[a]*2**j) for a in range(2) for j in range(2)]
        B += [(4+i,h[i]*lam[i//2]) for i in range(4)]
        C = [(a,2*lam[a]) for a in range(2)]
        C += [(2+i+4*(1-j),h[i]*lam[i//2]*2**j) for j in range(2) for i in range(4)]
        for i,j,k,l in product(range(6),range(8),range(10),range(2)):
            lhs = t.get((i,j,k,l),0)*A[i][1]*B[j][1]
            rhs = t.get((A[i][0],B[j][0],C[k][0],1-l),0)*C[k][1]
            assert (lhs-rhs)%p==0
    print("Four split reductions and 61,440 swap coefficient identities pass.")


if __name__ == "__main__":
    if sys.argv[1:] in ([], ["--write"]):
        data, rows = rational()
        sample(data, rows)
        table = [["member","i","j","k","coefficient"]]+[
            list(map(str,(t+1,i,j,k,v))) for (i,j,k,t),v in sorted(data.items())]
        path = Path(__file__).with_name("Individual-6810.csv")
        if sys.argv[1:]:
            with path.open("w",newline="") as stream:
                csv.writer(stream,lineterminator="\n").writerows(table)
        with path.open(newline="") as stream:
            assert list(csv.reader(stream))==table
    else:
        raise SystemExit(__doc__)
