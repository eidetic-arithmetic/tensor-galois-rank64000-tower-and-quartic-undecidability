"""Construct the two rational 8^4 tensors and their local certificates.

Bit 0 is the first bit. All sums and transforms are exact. The output
stores each nonzero integer entry as [site1,site2,site3,site4,value]
with site indices 0..7. A local certificate acts in the split bases.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import json

BITS = (0, 1)
X = tuple(product(BITS, repeat=4))
G = tuple(product(BITS, repeat=2))
SHIFTS = {(s,t): (s,t,s^t,s) for s,t in G}


def translate(x, h):
    return tuple(a^b for a,b in zip(x, h))


def site(x, i):
    return x[:i]+x[i+1:]


def sign(a, h):
    return (-1)**sum(x*y for x,y in zip(a, h))


def coeff(x, q):
    i, j, k, l = x
    return q if i^j^k and i^l else 1


def local_gauges(g):
    h = SHIFTS[next(u for u in [(1, 0), (1, 1)] if u != g)]
    x = (0, 0, 1, 1)
    exponents = Counter()
    for i, e in zip([i for i in range(4) if h[i]], (1,-1,1)):
        for z in (x, translate(x, SHIFTS[g])):
            exponents[i,site(z, i)] += e
        x = translate(x, tuple(int(i == j) for j in range(4)))
    for i in range(4):
        for z in X:
            assert exponents[i,site(z,i)] == exponents[i,site(translate(z, SHIFTS[g]),i)]
    for z in X:
        assert sum(exponents[i,site(z,i)] for i in range(4)) == int(coeff(z,5) == 5)
    return [[i, list(t), v] for (i,t), v in sorted(exponents.items()) if v]


def basis(i):
    points = tuple(product(BITS,repeat=3))
    orbit = {}
    reps = []
    for x in points:
        if x not in orbit:
            for g in G:
                z = translate(x, site(SHIFTS[g], i))
                assert z not in orbit
                orbit[z] = (len(reps), g)
            reps.append(x)
    assert len(reps) == 2
    return orbit, reps


BASES = [basis(i) for i in range(4)]


def rational(q):
    # Inverse Walsh transform, using sqrt(13),sqrt(17) symbolically.
    out = Counter()
    for x in X:
        coords = [BASES[i][0][site(x,i)] for i in range(4)]
        for chars in product(G,repeat=4):
            indices = tuple(4*o+G.index(c) for c,(o,_) in zip(chars, coords))
            signed_q = coeff(x,q)
            for c,(_,g) in zip(chars,coords):
                signed_q *= sign(c,g)
            out[indices] += signed_q
    ans = {}
    for key, v in out.items():
        if not v:
            continue
        a,b = (sum(G[i%4][j] for i in key) for j in BITS)
        assert a%2 == b%2 == 0
        ans[key] = v * 13**(a//2)*17**(b//2)
    return ans


def invert(tensor, q):
    """Forward transform including every inconsistent local tuple."""
    out = Counter()
    for key, value in tensor.items():
        chars = [G[i%4] for i in key]
        a,b = (sum(x[j] for x in chars) for j in BITS)
        v = Fraction(value, 256*13**(a//2)*17**(b//2))
        entries = []
        for i,(j,c) in enumerate(zip(key, chars)):
            o = BASES[i][1][j//4]
            entries.append([(translate(o,site(SHIFTS[g],i)),sign(c,g)) for g in G])
        for terms in product(*entries):
            coord, s = zip(*terms)
            out[coord] += v*s[0]*s[1]*s[2]*s[3]
    expected = {tuple(site(x,i) for i in range(4)): coeff(x,q) for x in X}
    assert {k:v for k,v in out.items() if v} == expected


def rank(tensor, rows):
    A = {}
    for key, n in tensor.items():
        r = tuple(key[i] for i in rows)
        c = tuple(key[i] for i in range(4) if i not in rows)
        A.setdefault(r,{})[c] = Fraction(n)
    pivots = {}
    for row in A.values():
        while row and min(row) in pivots:
            j = min(row)
            a = row[j]
            for s, b in pivots[j].items():
                v = row.get(s,0)-a*b
                if v:
                    row[s] = v
                else:
                    row.pop(s,None)
        if row:
            j = min(row)
            pivots[j] = {s:x/row[j] for s,x in row.items()}
    return len(pivots)


def main():
    data = {"format":[8]*4, "index_base":0, "orbit_representatives":[z[1] for z in BASES],
            "character_order":G, "local_exponents":{}, "tensors":{}}
    for g in G[1:]:
        data["local_exponents"]["".join(map(str,g))] = local_gauges(g)
    for q in (1,5):
        T = rational(q)
        invert(T,q)
        ranks = [rank(T,J) for n in [1,2] for J in combinations(range(4),n)]
        assert ranks == [8]*4+[16]*6
        data["tensors"][str(q)] = [list(k)+[v] for k,v in sorted(T.items())]
        print("q =",q,"nonzero entries",len(T),"single and pair ranks",ranks)
    print("Verified full inverse transforms and all 3 cyclic gauge certificates")
    # Odd prime tests in the global obstruction. The proof handles
    # the infinite place and every prime outside this list.
    for p, a, want in [(13,17,1),(17,13,1),(5,17,-1),(5,13,-1),(13,5,-1)]:
        assert pow(a,(p-1)//2,p) == want%p
    print("Hilbert-symbol residue checks: 5")
    return json.dumps(data, separators=(",",":"), sort_keys=True)+"\n"


if __name__ == "__main__":
    import sys
    result = main()
    path = Path(__file__).with_name("hasse.json")
    if sys.argv[1:] == ["--write"]:
        path.write_text(result)
    else:
        assert path.read_text() == result
