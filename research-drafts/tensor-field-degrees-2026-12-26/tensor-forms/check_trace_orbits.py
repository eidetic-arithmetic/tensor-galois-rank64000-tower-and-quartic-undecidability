"""Rebuild the S3 pair from integer trace products. Replay field witnesses."""
from copy import deepcopy
from itertools import product
from pathlib import Path
from random import Random
import json

from sympy import Matrix, Poly, eye, resultant, symbols, zeros
from trace_orbits import NotTrace, recognize, solve, verify, x


def trace_blocks(polynomials):
    """Direct sum of trace forms in polynomial bases. Also return 1 and x."""
    n = sum(Poly(f,x).degree() for f in polynomials)
    cube = [zeros(n) for _ in range(n)]
    unit, generator = zeros(n,1), zeros(n,1)
    pos = 0
    for f in polynomials:
        p = Poly(f,x)
        m = p.degree()
        mult = zeros(m)
        mult[:,m-1] = Matrix([-p.nth(i) for i in range(m)])
        for j in range(m-1):
            mult[j+1,j] = 1
        moments = [(mult**i).trace() for i in range(3*m-2)]
        for i,j,k in product(range(m),repeat=3):
            cube[pos+i][pos+j,pos+k] = moments[i+j+k]
        unit[pos] = 1
        generator[pos:pos+m,0] = mult[:,0]
        pos += m
    return cube, unit, generator


def scrambled(polynomials, seed, keep_generator=False):
    """Three independent changes. Optional first two probes are 1 and x."""
    rng = Random(seed)
    cells, unit, h = trace_blocks(polynomials)
    n = len(cells)

    def random_matrix():
        while True:
            A = Matrix(n,n,lambda i,j:rng.randrange(-2,3))
            if A.det():
                return A

    U,V,W = [random_matrix() for _ in range(3)]
    if keep_generator:
        U[:,0],U[:,1] = unit,h
        while not U.det():
            U = random_matrix()
            U[:,0],U[:,1] = unit,h
    cells = [V.T*s*W for s in cells]
    return [sum((t*u for t,u in zip(cells,U[:,i])), zeros(n)) for i in range(n)]


def pair():
    t = symbols("t")
    g = resultant(t**3-2,(x-t)**2+(x-t)+1,t)
    left = scrambled([x,x-1,g],251,True)
    right = scrambled([x**2+x+1,x**3-2,(x-1)**3-2],312,True)
    def values(cube):
        return [[[int(k) for k in row] for row in s.tolist()] for s in cube]
    return {"left":values(left),"right":values(right)}


def gray():
    a = scrambled([x,x-1,x**4-60*x**2+16],371,True)
    b = scrambled([x*x-13,x*x-17,x*x-221],192,True)
    return a,b


def five():
    # The first two coordinates of the left algebra are rational.
    a = scrambled([x,x-1,x**3-2],293,True)
    b = scrambled([x*x+x+1,x**3+x**2-2*x-1],196,True)
    def values(cube):
        return [[[int(k) for k in row] for row in s.tolist()] for s in cube]
    return {"left":values(a),"right":values(b)}


def rejection_tests():
    bad = [[zeros(2),zeros(2)],
           [eye(2),Matrix([[0,1],[0,0]])],
           [eye(3),Matrix([[0,1,0],[0,0,0],[0,0,0]]),
            Matrix([[0,0,0],[0,0,1],[0,0,0]])]]
    for t in bad:
        try:
            recognize(t)
        except NotTrace:
            continue
        raise AssertionError("invalid cube accepted")
    print("Rejected singular, nonreduced and noncommuting examples")


def compare_artifact(name, value, write):
    p = Path(__file__).with_name(name)
    doc = json.dumps(value,indent=2)+"\n"
    if write:
        p.write_text(doc)
    else:
        assert p.read_text()==doc, "artifact differs: "+name


def certificate_test(data, expected, tag, write):
    solution = solve(**data)
    compare_artifact(f"trace-{tag}.json",data,write)
    compare_artifact(f"trace-{tag}-certificate.json",solution,write)
    assert (solution["splitting_degree"],solution["field_multiples"],
            solution["primitive_degrees"],solution["symmetric_degrees"]) == expected
    for w in solution["witnesses"]:
        assert verify(data["left"],data["right"],w)
        corrupted = deepcopy(w)
        a = corrupted["changes"][0][0][0]
        a[0] = str(1+int(a[0]) if "/" not in a[0] else 0)
        assert not verify(data["left"],data["right"],corrupted)
    print(f"{tag} letters, splitting degree {expected[0]}, field multiples {expected[1]}, primitive degrees {expected[2]}")
    print("  Verified three matrix changes and rejected a changed coefficient at every witness degree")


def random_tests():
    # A second route for quadratic algebras. Equality over Q is equality
    # of square classes. Otherwise a single quadratic extension suffices.
    from math import isqrt
    numbers = [1, 2, 3, 5, 8, 12, 20, -1, -4]
    tested, equal = 0, 0
    for i,(a,b) in enumerate(product(numbers,repeat=2)):
        u = scrambled([x*x-a],10*i+1)
        v = scrambled([x*x-b],10*i+2)
        res = solve(u,v)
        same = a*b>0 and isqrt(a*b)**2 == a*b
        assert res["field_multiples"]==([1] if same else [2])
        assert res["primitive_degrees"]==("all" if same else [2])
        tested += 1
        equal += int(same)
    print(f"{tested} scrambled quadratic comparisons, {equal} rational matches")
    polynomials = [[x**3-2], [x**3+x*x-2*x-1], [x,x*x-7], [x,x,x]]
    for i,polys in enumerate(polynomials):
        for j in range(3):
            a = scrambled(polys, 381+21*i+j)
            b = scrambled(polys, 442+19*i+j)
            assert solve(a,b)["field_multiples"] == [1]
    print("12 scrambled cubic comparisons over four algebra types")
    # Non-Galois cubic versus split requires its whole degree-six closure.
    r = solve(scrambled([x**3-2],152),scrambled([x,x,x],154))
    assert r['field_multiples']==[6] and r['primitive_degrees']==[]
    # Support rational strings, including the scalar case.
    assert solve([[["1/2"]]],[[["-1/5"]]])["field_multiples"]==[1]
    print("A nonnormal cubic needs degree 6 to split. Rational scalar comparison passed.")


def main(write=False):
    rejection_tests()
    random_tests()
    gg = solve(*gray())
    assert (gg["splitting_degree"],gg["field_multiples"],gg["primitive_degrees"])==(4,[2],[2])
    print("Gray XI §19 pair recovered from integer cubes, all even degrees, primitive degree 2")
    certificate_test(pair(),(6,[2,3],[2,3],[2,3]),"eight",write)
    certificate_test(five(),(18,[6,9],[],[]),"five",write)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true',help='regenerate the JSON files')
    main(parser.parse_args().write)
