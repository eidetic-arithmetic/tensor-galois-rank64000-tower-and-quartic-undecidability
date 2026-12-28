"""Jointly concise swaps. Python 3, no dependencies.

python3 concise_swaps.py 5 9 11  # decide a format, in any order
python3 concise_swaps.py          # check coverage and the rational 6 x 8 x 10 pair
python3 concise_swaps.py --write  # also regenerate the CSV
The CSV is in trilinear coordinates. All indices except the member are zero based.
See Concise-Swaps.tex for the proof and basis order.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import csv
import sys


def admissible(*dims):
    a, b, c = sorted(dims)
    if a < 5 or (a <= 6 and b < 8):
        return False
    r = 8 if a < 7 else 7 if a == 7 else 5
    if c > 2*a*b-r:
        return False
    if (a, b) == (5, 8):
        return c % 4 == 0
    if (a, b) == (5, 9):
        return c % 4 != 3
    if (a, b) == (6, 8):
        return c % 2 == 0
    return True


def sums(a, b):
    return {i+j for i in a for j in b}


def half(a, b):
    if a < 5 or (a <= 6 and b < 8):
        return set()
    if a < 7:
        cycles = set(range(8, 57, 4))
        if (a, b) == (6, 8):
            # plane at 8, independent sixth label at 12 and up
            attainable = {8} | {x+4 for x in cycles}
            for j, k in product(range(7), range(3)):
                attainable.add(10 + 4*j + 8*k)
        else:
            attainable = cycles
            for _ in range(b-8):
                attainable = sums(attainable, [1, 2, 4, 5, 6] if a == 5 else range(1, 9))
    else:
        m, n = a-7, b-7
        high = {7 + 4*i + 2*j + k for i,j,k in product(range(15),range(3),range(2))}
        for _ in range(m+n):
            high = sums(high, [1, 3, 5, 7])
        attainable = sums(high, range(m*n+1)) | set(range(b, b+m))
    return {c for c in attainable if b <= c <= a*b}


def coverage():
    checked = 0
    for b in range(1, 33):
        for a in range(1, b+1):
            core = half(a,b)
            got = core | {2*a*b-c for c in core}
            for d in range(1, b):
                if (a >= 8 and d in (5,6)) or (a >= 7 and d >= 7) or (
                        a in (5,6) and d >= 8):
                    got.add(2*a*b-d)
            for c in range(b, 2*a*b+2):
                assert (c in got) == admissible(a,b,c), (a,b,c)
                checked += 1
    print(checked, "sorted formats through b=32 and c=2ab+1 match construction coverage.")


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
    # Keys (A, B, output, member). Members 0,1 correspond to X,Y.
    # A = Z + quartet, B = P_+ + P_- + d, C = U + V(e0) + V(e1).
    out = {}
    for t in range(2):
        for a in range(2):
            out[0,2*a,a,t] = (2,0,0,0)
            out[1,2*a+1,a,t] = one
        for i in range(4):
            a = i//2
            out[2+i,4+(i^1),1-a,t] = one
            s = (1,(-1)**a,(-1)**(i%2),0)
            for j in range(2):
                k = 2+i+4*j
                out[j,4+i,k,t] = one
                # I + (-1)^t M_i where M_i = [[1,-2s],[s,-1]].
                diag = 1+(-1)**(t+j)
                if diag:
                    out[2+i,2*a+j,k,t] = (diag,0,0,0)
                out[2+i,2*a+1-j,k,t] = tuple((-1)**t*(1 if j==0 else -2)*v for v in s)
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
    assert len({(1-2*(1+a*8+b*18)**2)%p for a,b in product([1,-1],repeat=2)})==4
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
        coverage()
        data, rows = rational()
        sample(data, rows)
        table = [["member","i","j","k","coefficient"]]+[
            list(map(str,(t+1,i,j,k,v))) for (i,j,k,t),v in sorted(data.items())]
        path = Path(__file__).with_name("Square-Swap.csv")
        if sys.argv[1:]:
            with path.open("w",newline="") as stream:
                csv.writer(stream,lineterminator="\n").writerows(table)
        with path.open(newline="") as stream:
            assert list(csv.reader(stream))==table
    elif len(sys.argv)==4:
        print("yes" if admissible(*map(int,sys.argv[1:])) else "no")
    else:
        raise SystemExit(__doc__)
