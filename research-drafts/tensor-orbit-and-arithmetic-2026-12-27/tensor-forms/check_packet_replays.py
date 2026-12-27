"""Independent, finite checks of signed packets and phase feedback."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod

from packet_replays import (
    Diagram, Eisenstein, ONE, ROOT3, ZERO, add, apply_matrix, apply_weyl, characteristic,
    dot, feedback, list_product, moment, move, pairing, product_function,
    quotient_splits, sadd, scale, tester, weyl_quotient,
)


def arc_diagram(arcs,vertices):
    return Diagram((tuple(range(len(arcs))),tuple(vertices)),
                   tuple((0,1,{j:arc[k] for j,arc in enumerate(arcs)}) for k in (0,1)))


def signed_components():
    # Two open directed walks of different lengths between the ends.
    # Both bypass arcs can carry the negative load. There is no directed
    # cycle, hence no positive compatible section of total one.
    graph = arc_diagram(((0,1),(1,2),(0,2),(0,2)),range(3))
    assert list(graph.components())==[graph] and graph.degree()==1
    parts = tuple(graph.times(graph).components())
    assert [(tuple(map(len,p.sets)),p.degree()) for p in parts] == [
        ((16,7),1),((0,1),0),((0,1),0)
    ]
    sections = [({0:1,1:1,2:k,3:-1-k},{0:0,1:1,2:0}) for k in range(-3,4)]
    assert all(graph.compatible(vector) and sum(vector[0].values())==1 for vector in sections)
    for a,b in product(sections,repeat=2):
        degrees = [sum(a[0][s]*b[0][t] for s,t in part.sets[0]) for part in parts]
        assert degrees==[1,0,0]
    print("signed acyclic diagram square gives one distinguished component and two without rational sections")
    print("  all 49 products of signed sections give the degree vector (1,0,0)")

    with_tails = arc_diagram(((0,1),(1,2),(0,2),(3,0),(2,4)),range(5))
    assert with_tails.degree()==1
    tail_parts = tuple(with_tails.times(with_tails).components())
    assert sum(part.degree()==1 for part in tail_parts)==1
    assert sum(tuple(map(len,part.sets))==(1,2) and part.degree()==0
               for part in tail_parts)==2
    print("tails give two discarded product components nonempty on both sorts")

    cycle = arc_diagram(((0,1),(1,2),(2,0)),range(3))
    assert cycle.degree()==3 and list(cycle.components())==[cycle]
    decomposition = tuple(cycle.times(cycle).components())
    assert len(decomposition)==3 and all(p.degree()==3 for p in decomposition)
    degrees = [sum(Fraction(1,9) for _ in p.sets[0]) for p in decomposition]
    assert degrees==[Fraction(1,3)]*3
    print("nonintegral cycle square gives three rational components of degree 1/3 and no signed component")

    c = graph.times(cycle)
    assert list(c.components())==[c] and c.degree()==3
    for a in sections:
        for k in (0,1):
            section = {(x,y): Fraction(a[k][x],3) for x,y in c.sets[k]}
            # The relation is equality of cycle phases, a union of product
            # components with diagonal included. Signed twins merge to 1/3.
            q = sum(u*v for (x,y),u in section.items() for (z,t),v in section.items() if y==t)
            assert q==Fraction(1,3)
    print("phase-diagonal positivity gives 1/3 even for signed rational weights")


def universal_tester():
    m = 6
    for degree in (1,2,3):
        D = tester(m,degree)
        assert min(D.values())>0
        for u in product(range(m),repeat=degree):
            expected = (m+1)*m**degree if not any(u) else (
                m**degree if len(set(u))==1 and gcd(u[0],m)==1 else 0
            )
            assert moment(m,D,u)==Eisenstein(expected)
    assert prod(moment(m,tester(m,2),(1,1)) for _ in range(3))==Eisenstein(46656)
    print("all 258 universal D moments at degrees 1–3 checked with triangle sum 46656")

    # Incidence twists (one vector per vertex) dictate the edge gauges.
    twists = ((1,2),(3,1),(2,4))
    original = (
        ((0,0),(1,1),(3,2)),
        ((1,3),(2,2),(5,0)),
        ((1,0),(2,4),(0,2)),
    )
    D = tester(6,2)
    left_lists,right_lists = [],[]
    for vertex,c in enumerate(twists):
        old = original[vertex]
        lifted = tuple(add(a,c,6) for a in old)
        new = tuple(add(a,(j,-j),6) for j,a in enumerate(lifted))
        assert Counter(new)!=Counter(lifted)
        assert moment(6,Counter(new),(1,1))==moment(6,Counter(lifted),(1,1))
        left,right = list_product(6,Counter(lifted),D),list_product(6,Counter(new),D)
        assert left==right
        left_lists.append(left)
        right_lists.append(right)
    for v in range(3):
        w = (v+1)%3
        gauge = (twists[v][1]+twists[w][0])%6
        for left,right in product(left_lists[v],right_lists[w]):
            # Undo the local twists at the A endpoints and put their product
            # into the A edge constant; this is the explicit matched entry.
            a,b = (left[1]-twists[v][1])%6,(right[0]-twists[w][0])%6
            assert (gauge+a+b)%6==(left[1]+right[0])%6
    print("three nonidentical local phase lists match after D and edge-gauge correction")


def odd_magnitude_records():
    left = {
        (0,0):Counter({(0,0):1,(3,0):1}),
        (1,0):Counter({(0,1):1,(1,2):1}),
        (0,1):Counter({(0,3):2}),
    }
    # Twist individually inside each free monomial; the signed list with
    # zero Q remains zero, even though its phases and other moments change.
    right = {
        (0,0):Counter({(1,5):1,(5,4):1}),
        (1,0):Counter({(2,5):1,(0,3):1}),
        (0,1):Counter({(1,2):1,(2,1):1}),
    }
    D = tester(6,2)
    for mono,L in left.items():
        R = right[mono]
        assert sum(L.values())==sum(R.values())
        assert moment(6,L,(1,1))==moment(6,R,(1,1))
        assert list_product(6,L,D)==list_product(6,R,D)
    adversarial = right.copy()
    adversarial[(1,0)],adversarial[(0,1)] = adversarial[(0,1)],adversarial[(1,0)]
    # Monomials 2 on either incidence have equal scalar products, so an
    # untagged sum agrees despite unequal free-coordinate records.
    def untagged(table):
        return sum((Fraction(2)**sum(mono)*moment(6,row,(1,1))
                    for mono,row in table.items()),ZERO)
    assert untagged(left)==untagged(adversarial)
    assert any(list_product(6,left[m],D)!=list_product(6,adversarial[m],D) for m in left)

    mixed = ((0,0),(1,0),(-1,0),(0,1),(0,-1))
    assert len({(a+2*b)%7 for a,b in mixed})==len(mixed)
    print("signed zero fiber and grouped moments agree, swapped free coordinates detected")


def direct_weyl_witness():
    # A genuinely nonlinear mixed matrix, with odd phase entries. At x
    # the left phases add to (1,-1,0) and the right to (1,0,0).
    left = ((0,), (1,2), (0,1,2))
    right = ((0,), (0,1,2), (0,1,2))
    q = {}
    n = {}
    for x,y in product(range(3),repeat=2):
        entries = [ROOT3[(x*y+a+b)%3] for a,b in product(left[x],right[y])]
        q[x,y] = sum(entries,ZERO)
        n[x,y] = len(entries)
    assert sum(q.values(),ZERO)==ZERO and any(q.values())
    assert q[0,0]==ONE and q[1,0]==-ONE
    def entry(x,y):
        return ROOT3[(x*y+left[x][0]+right[y][0])%3]

    assert entry(0,0)*entry(1,1)/(entry(0,1)*entry(1,0))==ROOT3[1]
    quotient = weyl_quotient(q)
    assert len(quotient.stabilizer)==3 and len(quotient.orthogonal)==27
    assert len(quotient.values)==9
    for u in product(range(3),repeat=2):
        if any(n[add(x,u)]!=value for x,value in n.items()):
            continue
        assert not any(u) or any(bool(q[x])!=bool(q[add(x,u)]) for x in q)
    assert_block_feedback(q,n)
    print("full odd-phase matrix with nonlinear mixed ratio, zero multiplier sum and nine-point Weyl quotient")


def assert_block_feedback(f,n):
    support = [x for x in f if f[x]]
    correlation = {d:sum(value*n[add(x,d)] for x,value in n.items()) for d in n}
    triples = {(f[x].norm(),n[y],correlation[add(x,scale(y,-1))])
               for x,y in product(support,n)}
    tau,rho = next((a,b) for a,b in product(range(1,15),repeat=2)
                   if len({s*c**(2*a)*r**(2*b) for s,c,r in triples})==len(triples))
    doubled = {x+y: f[x]*n[y]**tau*correlation[add(x,scale(y,-1))]**rho
               for x,y in product(n,repeat=2)}
    quotient = weyl_quotient(doubled)
    assert len(quotient.characteristic)==6561
    assert all(not any(key[1][2:]) for key in quotient.stabilizer)
    z = (0,0,0,0)
    assert all(quotient.characteristic[s]==ONE for s in quotient.stabilizer if s[1]==z)


def weyl_operator_law():
    h = {(0,):ONE,(1,):Eisenstein(2)}
    points = tuple(product(range(3),repeat=1))
    S = tuple(product(points,repeat=2))
    for s,t in product(S,repeat=2):
        applied = apply_weyl(apply_weyl(h,*t),*s)
        product_main = apply_weyl(h,*sadd(s,t))
        phase = ROOT3[2*pairing(s,t)%3]
        assert applied=={x:phase*z for x,z in product_main.items()}
    failed_normalization = {x:ROOT3[x[0]] for x in points}
    try:
        weyl_quotient(failed_normalization)
    except ValueError:
        pass
    else:
        raise AssertionError("a nontrivial pure translation was normalized away")
    print("all 81 Weyl operator products checked, including the pure-translation obstruction")


def cq_witness():
    # A nonzero offset in the support produces a nontrivial stabilizer
    # character before normalization and a genuine quotient afterward.
    f = {(0,2):ONE,(1,2):Eisenstein(2)}
    quotient = weyl_quotient(f)
    assert quotient.translation==(0,2)
    assert len(quotient.stabilizer)==3 and len(quotient.values)==9
    transformed = move(f,((1,0),(0,1)),quotient.translation)
    assert characteristic(transformed)==quotient.characteristic

    # Exact split uniqueness on a product of two nonflat functions.
    h = {(0,):ONE,(1,):Eisenstein(2)}
    k = {(0,):Eisenstein(2),(1,):ONE}
    both = weyl_quotient(product_function(h,k))
    splits = quotient_splits(both)
    assert len(splits)==2 and splits[0]==tuple(reversed(splits[1]))
    for plane,_ in splits:
        assert (all(s[0][0]==s[1][0]==0 for s in plane)
                or all(s[0][1]==s[1][1]==0 for s in plane))
    print("Weyl normalization removes a nontrivial character and the product has exactly its two ordered splits")


def weyl_affine(left,right,diag,t):
    """Check the full affine Weyl identity, including zero values."""
    C,D = characteristic(left),characteristic(right)
    factors = tuple(tuple(diag[i] if i==j else 0 for i in range(len(diag))) for j in range(len(diag)))
    assert move(right,factors,t)=={x:left.get(x,ZERO) for x in move(right,factors,t)}
    for (u,chi),value in C.items():
        target = (tuple(a*b%3 for a,b in zip(diag,u)),tuple(a*b%3 for a,b in zip(diag,chi)))
        assert value==ROOT3[-dot(target[1],t)%3]*D[target]


def transformed_target(left,diag,t):
    """Choose right so left(x)=right(Tx+t), with T its own inverse."""
    inverse_shift = tuple((-a*b)%3 for a,b in zip(diag,t))
    return move(left,tuple(tuple(diag[i] if i==j else 0 for i in range(len(diag)))
                           for j in range(len(diag))),inverse_shift)


def physical_affine(source,target,diag,translation):
    """Realize the two functions as actual full odd-phase matrices and compare.

    The second vertex has zero accumulated one-variable weight off its
    origin. Its uniform phase lists there absorb the affine gauge.
    """
    points = tuple(product(range(3),repeat=len(diag)))
    zero = (0,)*len(diag)

    def left_phases(value):
        assert value.b==0 and type(value.a)==int
        k = value.a
        return (0,)*k if k>0 else (1,2)*(-k) if k<0 else (0,1,2)

    def right_phases(y):
        return (0,) if y==zero else (0,1,2)

    def transform(x):
        return tuple(a*b%3 for a,b in zip(diag,x))

    for x,y in product(points,repeat=2):
        u,v = add(transform(x),translation),transform(y)
        source_phases = left_phases(source.get(x,ZERO))
        target_phases = left_phases(target.get(u,ZERO))
        assert source_phases==target_phases
        gauge = dot(translation,v)
        right = tuple((b-gauge)%3 for b in right_phases(y))
        assert Counter(right)==Counter(right_phases(v))
        for a,(b,new_b) in product(source_phases,zip(right_phases(y),right)):
            assert (dot(x,y)+a+b)%3==(dot(u,v)+a+new_b)%3


def routed_common_factor():
    triangle = {(0,0):ONE,(1,0):ONE,(0,1):Eisenstein(-2)}
    visible = {(0,0):ONE,(1,0):ONE,(0,1):Eisenstein(2)}
    assert not all(weyl_quotient(visible).values.values())
    functions = {"A0":triangle,"A1":visible}
    preprocessed = weyl_quotient(triangle)
    assert len(preprocessed.stabilizer)==1
    assert not all(preprocessed.values.values())  # routing includes zeros on the quotient
    assert not quotient_splits(preprocessed)
    arrows = (
        ("A0","B0",(-1,1),(1,1)),
        ("A1","W1",(-1,1),(1,0)),
        ("W1","W2",(1,1),(2,0)),
        ("W2","B1",(-1,1),(2,0)),
        ("W3","W3",(1,1),(0,0)),
    )
    functions["W3"] = {(0,0):Eisenstein(4)}
    for source,target,diag,t in arrows:
        functions[target] = transformed_target(functions[source],diag,t)
        weyl_affine(functions[source],functions[target],diag,t)
        physical_affine(functions[source],functions[target],diag,t)
    assert sum(triangle.values(),ZERO)==ZERO
    assert all(sum(functions[w].values(),ZERO) for w in ("W1","W2","W3"))
    assert prod(sum(functions[w].values(),ZERO) for w in ("W1","W2","W3"))==Eisenstein(64)

    src = ("A0","A1","W1","W2","W3")
    dst = ("B0","B1","W1","W2","W3")
    matrix = [[0]*10 for _ in range(10)]
    translation = [0]*10
    for source,target,diag,t in arrows:
        i,j = src.index(source)*2,dst.index(target)*2
        for k in (0,1):
            matrix[j+k][i+k] = diag[k]%3
            translation[j+k] = t[k]

    def block(rows,cols):
        return tuple(tuple(matrix[i][j] for j in cols) for i in rows)

    base,common = range(4),range(4,10)
    U,h = feedback(block(base,base),block(base,common),block(common,base),
                   block(common,common),tuple(translation[:4]),tuple(translation[4:]),5)
    assert [U[i][i] for i in range(4)]==[2,1,1,1]
    assert h==(1,1,2,0)

    left = product_function(functions["A0"],functions["A1"])
    right = product_function(functions["B0"],functions["B1"])
    for x in product(range(3),repeat=4):
        assert left.get(x,ZERO)==right.get(add(apply_matrix(U,x),h),ZERO)
    for i in range(2):
        diag = tuple(U[j][j] for j in range(2*i,2*i+2))
        weyl_affine(functions[f"A{i}"],functions[f"B{i}"],diag,h[2*i:2*i+2])
        physical_affine(functions[f"A{i}"],functions[f"B{i}"],diag,h[2*i:2*i+2])
    print("full odd-phase Weyl routing uses one direct path, two common-factor hops through zeros, one disjoint cycle")
    print("  zero input sum and nonzero common sum 64 with routed translation (1,1,2,0) checked")


if __name__ == "__main__":
    signed_components()
    universal_tester()
    odd_magnitude_records()
    direct_weyl_witness()
    weyl_operator_law()
    cq_witness()
    routed_common_factor()
