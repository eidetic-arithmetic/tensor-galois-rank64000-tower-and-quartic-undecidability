"""Replay the two field witnesses and check the inverse theorem arithmetic."""
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from math import lcm
from pathlib import Path
from sympy import QQ, isprime
from sympy.polys.matrices import DomainMatrix
from algebra_logic import example, field, lift_form, words, split, power, conjunction
from spectra import Eventual, Spectrum


def basis(a):
    return {i:c for i,c in enumerate(a) if c}


def dot(m):
    rows = defaultdict(dict)
    for i,j,h,c in m["entries"]:
        assert h not in rows[i,j] and c
        rows[i,j][h] = c

    def mul(x,y):
        s = {}
        for i,a in x.items():
            for j,b in y.items():
                for h,c in rows.get((i,j),{}).items():
                    s[h] = s.get(h,0) + a*b*c if h in s else a*b*c
        return {i:c for i,c in s.items() if c}
    return mul


def verify_associative(m):
    u = basis(m["unit"])
    e = [{i:1} for i in range(len(m["unit"]))]
    mul = dot(m)
    assert all(mul(u,x) == mul(x,u) == x for x in e)
    for x,y,z in product(e,repeat=3):
        assert mul(mul(x,y),z) == mul(x,mul(y,z))


def verify_map(data,m):
    K = field(m["polynomial"])
    n = len(data["X"]["unit"])
    A = [[K.zero]*n for _ in range(n)]
    for i,j,cs in m["row_column_value"]:
        assert not A[i][j]
        A[i][j] = sum((K.convert(QQ.convert(Fraction(c))) * K.unit**l
                       for l,c in enumerate(cs)),K.zero)
    if not DomainMatrix(A,(n,n),K).det():
        return False

    def apply(x):
        return basis([sum((row[i]*c for i,c in x.items()),K.zero) for row in A])
    e = [{i:1} for i in range(n)]
    fs = [apply(x) for x in e]
    source,target = dot(data["X"]),dot(data["Y"])
    if apply(basis(data["X"]["unit"])) != basis([K(i) for i in data["Y"]["unit"]]):
        return False
    return all(apply(source(e[i],e[j])) == target(fs[i],fs[j])
               for i,j in product(range(n),repeat=2))


def replay():
    data = json.loads(Path("logic-28.json").read_text())
    assert data==example()
    for name in ("X","Y"):
        verify_associative(data[name])
    for m in data["maps"]:
        assert verify_map(data,m)
        bad = deepcopy(m)
        bad["row_column_value"][0][2] = ["2"]
        assert not verify_map(data,bad)
        changed = deepcopy(data)
        changed["Y"]["entries"][-1][-1] += 1
        assert not verify_map(changed,m)
    print("28^3 tables with 84 entries each. Both units and 43904 associative triples verified.")
    print("Two invertible field maps, 1568 products checked. All four changed inputs rejected.")
    pair = conjunction([(split(2),power([-2,0,1])),(split(1),split(1))])
    for m in pair:
        verify_associative(vars(m))
    assert [m.n for m in pair]==[11,11]


def rank_mod(rows,p=101):
    """Sparse echelon form. The input is an iterator of sparse matrix rows."""
    lead = {}
    for row in rows:
        r = {i:x%p for i,x in row.items() if x%p}
        while r:
            i = min(r)
            if i not in lead:
                z = pow(r[i], -1, p)
                lead[i] = {j:(x*z)%p for j,x in r.items()}
                break
            t = r[i]
            for j,x in lead[i].items():
                v = (r.get(j,0)-t*x)%p
                if v:
                    r[j] = v
                elif j in r:
                    del r[j]
    return len(lead)


def check_forms():
    for dims,terms in [((1,1,1),[(0,0,0,1)]),
                       ((2,1,1),[(0,0,0,1),(1,0,0,3)]),
                       ((2,2,2),[(0,1,0,5),(1,1,0,-7),(1,0,1,13)])]:
        for alt in (False,True):
            n,raw,(U,P,Q) = lift_form(dims,terms,alt)
            form = {(a,b,c):v for a,b,c,v in raw}
            assert all(form[b,c,a]==v and form[b,a,c]==(-v if alt else v)
                       for (a,b,c),v in form.items())
            # A linear system with n^2 unknowns for a centroid operator C.
            # Test Phi(Cx,y,z)=Phi(x,Cy,z) on all triples.
            rows = defaultdict(Counter)
            for (a,b,c),v in form.items():
                for j in range(n):
                    rows[j,b,c][a*n+j] += v
                    rows[a,j,c][b*n+j] -= v
            assert rank_mod(rows.values())==n*n-1
            r = sum(dims)
            for mask in range(8):
                u = [U[i][0] for i in range(3) if mask>>i&1]
                contractions = defaultdict(Counter)
                for (a,b,c),v in form.items():
                    if a in u and b>=r and c>=r:
                        contractions[b][c] += v
                assert rank_mod(contractions.values()) == 2*mask*(1+r)
            for x in range(r,n):
                ctr = defaultdict(dict)
                for (a,b,c),v in form.items():
                    if x==a:
                        ctr[b][c] = v
                assert rank_mod(ctr.values())<=2*r
        print(f"Symmetric and alternating lifts in dimension {n}: centroid rank {n*n-1} mod 101, all eight supports.")


def parity_test():
    tests = 0
    for t in range(1,10):
        chunks = [words(t,i) for i in (0,1)]
        for equal in product((0,1),repeat=t):
            def reduced(w):
                return tuple(0 if bit else v for bit,v in zip(equal,w))
            a,b = (Counter(map(reduced,chunk)) for chunk in chunks)
            assert (a==b)==any(equal)
            tests += 1
    print("Parity truth tables:",tests,"assignments through nine simultaneous tests")


def sets(items):
    for mask in range(2**len(items)):
        yield tuple(v for i,v in enumerate(items) if (mask>>i)&1)


def set_test():
    candidates = set()
    for ideals in sets([1,2,3,4,5,6]):
        for flips in sets([1,2,3,4,5,6]):
            candidates.add(Eventual(ideals, flips))
    for d in candidates:
        run = [i for i in range(1,133) if i in d]
        assert d.first()==min(run,default=None)
        assert d.upward()==all(m in d for a in run for m in range(a,129,a))
        assert d.additive()==all(i+j in d for i in run for j in run)
        period = lcm(1,*d.bases)
        assert d.density()==Fraction(sum(i in d for i in range(7,7+period)),period)
        if d.upward():
            attainable = {0}
            g = []
            for a in run:
                if a not in attainable:
                    g.append(a)
                    for h in range(a,133):
                        if h-a in attainable:
                            attainable.add(h)
            assert d.trace_generators()==tuple(g)
    ds = [d for d in candidates if d.upward()]
    for a,b in product(ds,repeat=2):
        assert (a<=b)==all(i not in a or i in b for i in range(1,128))
        u,v = a|b,a&b
        assert all((i in u)==(i in a or i in b) and (i in v)==(i in a and i in b)
                   for i in range(1,68))
    print("Canonical arithmetic:",len(candidates),"sets and",len(ds)**2,"pairs of upward sets")


def joint_test():
    # Enumerate assignments 0=absent, 1=D, 2=P, 3=S at degrees 2 through 7.
    # For delayed progressions a mock cutoff is sufficient for verifying
    # the combinatorics. No assertion on a local number field uses this value.
    good = bad = 0
    choices = [(),(2,),(3,),(4,),(2,3),(3,4)]
    for A,B in product(choices,repeat=2):
        if not Eventual(B)<=Eventual(A):
            continue
        for bits in product(range(4),repeat=6):
            def dset(bases, threshold):
                tail = Eventual(bases)
                return Eventual(bases,[d for d,b in enumerate(bits,2)
                                        if tail.eventual(d)!=(b>=threshold)])
            d,p,s = dset(A,1),dset(B,2),dset(B,3)
            ok = (all(i not in d or m in d for i in range(2,8)
                      for m in range(i,62,i)) and
                  all(i not in d or i in p for i in (2,3,5,7)) and
                  (2 not in d or 2 in s) and
                  all(i in d or p.eventual(i) for i in A if isprime(i)))
            try:
                sp = Spectrum(d,p,s)
            except ValueError:
                assert not ok
                bad += 1
                continue
            assert ok
            good += 1
            fixed = list(sp.fixed({2:4,3:3}))
            raw = set(i for i,_ in fixed)
            prim = {i for i,t in fixed if t!='tower'}
            sym = {i for i,t in fixed if t=='symmetric'}
            assert all(not isprime(i) for i in raw-prim)
            assert 2 not in prim-sym
            tails = [(t.c*t.g,t.c==1,t.cutoff({2:4,3:3}[t.p])) for t in sp.tails()]
            for i in range(1,61):
                Bnow = any(i%a==0 and yes and i>L for a,yes,L in tails)
                Dnow = any(i%a==0 and i>L for a,_,L in tails) or any(i%x==0 for x in raw)
                assert (Dnow,i in prim or Bnow,i in sym or Bnow)==(i in d,i in p,i in s)
    print("Joint degree patterns:",good,"valid descriptions reconstructed,",bad,"rejected")
    for d,p,s in [(Eventual((1,),[1]),Eventual((1,),[1]),Eventual((1,),[1])),
                  (Eventual((2,)),Eventual((2,)),Eventual((),(2,))),
                  (Eventual((2,)),Eventual((3,)),Eventual((3,))),
                  (Eventual((1,)),Eventual((1,)),Eventual((1,),[5]))]:
        try:
            Spectrum(d,p,s)
        except ValueError:
            continue
        raise AssertionError("forbidden exception accepted")
    assert Spectrum.single([1]).D.first()==1
    assert Spectrum.single([]).D.first() is None
    assert Spectrum.single([2,3]).D.trace_generators()==(2,3)
    assert Spectrum.single([4], [4]).D.trace_generators()==(8,12)


if __name__ == "__main__":
    replay()
    check_forms()
    parity_test()
    set_test()
    joint_test()
