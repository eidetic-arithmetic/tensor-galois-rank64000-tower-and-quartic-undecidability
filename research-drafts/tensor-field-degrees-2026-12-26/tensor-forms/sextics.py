"""An explicit pair of degree-six fields with isomorphism degrees 36 or 90
and their multiples. All resolvent coefficients are certified over Z."""
from itertools import combinations, permutations
from math import prod
from sympy import Poly, symbols

x = symbols('x')
F = Poly(x**6 - x**3 - 3*x*x - 1, x)
SPLIT = 1289


def pentads():
    edges = list(combinations(range(6),2))
    matchings = [m for m in combinations(edges,3) if len(set().union(*m))==6]
    sets = [p for p in combinations(matchings,5) if len(set().union(*p))==15]
    assert len(matchings)==15 and len(sets)==6
    return [frozenset(map(frozenset,p)) for p in sets]


def evaluate(P, roots):
    # Each monomial is a squared edge product times a different edge
    # product in the same perfect matching.
    answer = 0
    for M in P:
        a = [roots[i]*roots[j] for i,j in M]
        answer += sum(u*u*v for u,v in permutations(a,2))
    return answer


def resolvent(f, p):
    B = 1+max(abs(int(c)) for c in f.all_coeffs()[1:])
    bound = (1+30*B**6)**6
    roots = [a for a in range(p) if f.eval(a)%p == 0]
    assert len(roots)==6
    modulus = p
    while modulus <= 2*bound:
        modulus *= p
        roots = [(a-int(f.eval(a))*pow(int(f.diff().eval(a)),-1,modulus))%modulus
                 for a in roots]
    assert all(f.eval(a)%modulus==0 for a in roots)
    val = [evaluate(P,roots)%modulus for P in pentads()]
    poly = Poly(prod(x-r for r in val),x)
    centered = [int((c+modulus//2)%modulus - modulus//2) for c in poly.all_coeffs()]
    return Poly.from_list(centered,x)


def action(g,P):
    return frozenset(frozenset(tuple(sorted((g[i],g[j]))) for i,j in M) for M in P)


def compare():
    sets = pentads()
    pairs = []
    for g in permutations(range(6)):
        if sum(g[i]>g[j] for i,j in combinations(range(6),2))%2==0:
            h = tuple(sets.index(action(g,P)) for P in sets)
            pairs.append((g,h))
    assert len(set(h for _,h in pairs))==360
    unseen, sizes = set(permutations(range(6))),[]
    while unseen:
        a = min(unseen)
        orb = {tuple(h[a[g.index(i)]] for i in range(6)) for g,h in pairs}
        assert orb<=unseen
        sizes.append(len(orb))
        unseen -= orb
    return sorted(sizes)


if __name__=="__main__":
    print("sextic",F.as_expr())
    assert F.is_irreducible and F.discriminant()==837**2
    for p,typ in [(2,[1,5]),(17,[1,1,1,3])]:
        f = F.set_modulus(p)
        degrees = sorted(h.degree() for h,e in f.factor_list()[1])
        assert f.is_sqf and degrees==typ
        print("mod",p,"degrees",degrees)
    g = resolvent(F,SPLIT)
    print("pentad resolvent",g.as_expr())
    assert g.is_irreducible
    h = Poly(g.as_expr().subs(x,3*x-3).expand()/3**6,x)
    assert h == Poly(x**6+217*x**3-2883*x+1922,x)
    print("reduced partner",h.as_expr())
    ds = compare()
    print("orbit sizes on bijections",ds)
    mins = sorted({a for a in ds if all(a==b or a%b for b in ds)})
    print("divisibility minima",mins)
    assert mins==[36,90]
