"""Exhaustive subspace checks and the full quintic field count."""
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
from collections import Counter
from check_field_lattices import subspaces, tables
from intermediate_fields import avoiding, polynomial, count_fields, second_quintic_map
from trace_orbits import verify


def pencil_test(p,n):
    spaces = {S:len(basis) for S,basis in subspaces(p,n).items()}
    by_dim = [[S for S in spaces if spaces[S]==k] for k in range(n+1)]
    attempts = hits = 0
    for k in range(1,n):
        kernels = by_dim[k]
        avoiding_masks = [sum(1<<j for j,U in enumerate(by_dim[n-k]) if len(U&K)==1)
                          for K in kernels]
        # All (p+1)-subsets at this dimension. Bit i records an actual complement.
        for row in combinations(range(len(kernels)),p+1):
            attempts+=1
            available = avoiding_masks[row[0]]
            for i in row[1:]:
                available &= avoiding_masks[i]
                if not available:
                    break
            if not available:
                sub = [kernels[i] for i in row]
                assert len(frozenset.intersection(*sub))==p**(k-1)
                assert len(frozenset.union(*sub))==p**(k+1)
                assert any(all(len(S&K)==1 for K in sub) for S in by_dim[n-k-1])
                hits+=1
    if n<=3 and p<=3:
        choices = [K for K in spaces if spaces[K]<n]
        for row in combinations_with_replacement(choices,p+1):
            if len(set(row))==p+1 and len({spaces[K] for K in row})==1:
                continue  # already checked in the equal-dimension loop
            attempts += 1
            m = n-max(spaces[K] for K in row)
            if not any(all(len(S&K)==1 for K in row) for S in by_dim[m]):
                assert len(set(row))==p+1 and all(spaces[K]==n-m for K in row)
                assert len(frozenset.intersection(*row))==p**(n-m-1)
                assert len(frozenset.union(*row))==p**(n-m+1)
                hits += 1
    print(f"F{p}^{n}: {attempts} kernel lists, {hits} failures, all pencils.")


def mobius_test():
    checked = 0
    for p,n in [(2,3),(2,4),(3,3)]:
        spaces = {S:len(basis) for S,basis in subspaces(p,n).items()}
        choices = [K for K in spaces if spaces[K]<n]
        for size in (1,2,3):
            for i,row in enumerate(combinations_with_replacement(choices,size)):
                if n==4 and i%17!=0:
                    continue
                actual = Counter(r for S,r in spaces.items() if all(len(S&K)==1 for K in row))
                assert avoiding(p,n,row,spaces)==tuple(actual[r] for r in range(n+1))
                checked += 1
    print("Subspace Möbius formula compared directly on",checked,"lists.")


def quintics():
    data = json.loads(Path("quintic-fields.json").read_text())
    other = json.loads(Path("quintic-other.json").read_text())
    assert second_quintic_map()==other
    assert verify(data["left"],data["right"],other)
    spaces = {S:len(basis) for S,basis in subspaces(5,2).items()}
    axes = [frozenset((x,y) for x,y in product(range(5),repeat=2) if (x,y)[i]==0)
            for i in (0,1)]
    coeff = avoiding(5,2,axes,spaces)
    assert coeff==(1,4,0)
    P1 = polynomial([(1,True,coeff)])
    P2 = polynomial([(1,False,coeff)])
    P4 = polynomial([(1,False,[1,0]),(1,False,[1,0])])
    classes = [(4,1,2,P1,[P1,P2,P4,P4]),(2,1,0,P2,[P2,P2,P4,P4]),
               (1,1,0,P4,[P4]*4)]

    # Independent subgroup enumeration and explicit conjugacy on all successes.
    elts = list(product(range(4),range(5),range(5)))
    def op(g,h):
        a,x,y = g
        b,z,w = h
        return ((a+b)%4,(x+2**a*z)%5,(y+(-2)**a*w)%5)
    _,conj,groups = tables(elts,op)
    def fixed(H,y):
        def letter(i,u):
            a,b,c = elts[i]
            return (c+(-2)**a*u if y else b+2**a*u)%5
        return sum(all(letter(i,u)==u for i in groups[H]) for u in range(5))
    good = {H:fixed(H,True)==fixed(H,False) for H in groups}
    answers = {}
    for d in range(1,101):
        candidates = {H for H in groups if 100==d*len(H)
                      and all(val for T,val in good.items() if T<=H)}
        embedded = len(candidates)
        abstract = 0
        while candidates:
            H = next(iter(candidates))
            abstract += 1
            for row in conj:
                candidates.discard(frozenset(row[g] for g in H))
        assert count_fields(5,2,d,classes)==(embedded,abstract)
        if embedded:
            answers[d] = embedded,abstract
    print("Quintic witnesses inside joint extension (embedded fields, classes):",answers)
    print("Other degree-ten map verified on both 5^3 cubes.")


if __name__=="__main__":
    quintics()
    mobius_test()
    for p,n in [(2,3),(3,3),(2,4),(3,4),(5,3)]:
        pencil_test(p,n)
