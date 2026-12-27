"""Small exact checks for even feedback and dyadic buffers."""

from itertools import product

from dyadic_replays import (
    Group, Roots, blockdiag, even_record, exchange, fourier_translate, gram,
    identity, inverse_mod, mixed_pairing, mm, pairing, quaternion_left,
    quaternion_sign, realize_buffer, refinement, transpose, weyl_characteristic,
)


def polar_identity(group, phases, form, m):
    for x,y in product(group.points,repeat=2):
        assert mixed_pairing(phases,x,y,group,m)==pairing(form,x,y,m)


def all_fourier_phases():
    r = Roots(4)
    line = Group((2,))
    sign = {(0,):0,(1,):2}
    assert r.total(r.phase(a) for a in sign.values())==r.zero
    c, shifted, s = fourier_translate(line,sign,r)
    assert c==(1,) and s==r.scale(r.one,2)
    assert set(shifted.values())=={0}

    # Diagonal nonsquares on both C2 factors and the cross pairing -1.
    H = Group((2,2))
    form = ((2,2),(2,2))
    eta = refinement(H,form,4)
    polar_identity(H,eta,form,4)
    eta = {x:(a+2*x[0])%4 for x,a in eta.items()}
    assert r.total(r.phase(a) for a in eta.values())==r.zero
    char, etat, total = fourier_translate(H,eta,r)
    assert any(char) and total!=r.zero
    polar_identity(H,etat,form,4)
    print("sign Fourier translation removes a zero sum and a quadratic chirp over mu_4 also becomes nonzero")

    cases = ((2,2,1),(4,4,1),(2,4,2),(4,8,2),(2,8,4))
    for n,m,b in cases:
        group = Group((n,))
        try:
            values = refinement(group,((b,),),m)
        except ValueError:
            assert m<=n
        else:
            assert m>n
            polar_identity(group,values,((b,),),m)
    print("the nonsquare C2 diagonal has no mu_2 refinement and doubling roots repairs the C4 case")


def assert_zero_quotient(F, G, roots, support, c):
    characteristic = weyl_characteristic(G,F,roots)
    K = {s for s,z in characteristic.items() if roots.norm(z)==roots.one}
    expected = {(u,chi) for u,chi in product(G.points,repeat=2)
                if u in support and all(G.exponent(chi,x,roots.m)==c(u,x) for x in support)}
    assert K==expected and len(K)==len(G.points)
    L = {(u,chi) for u,chi in product(G.points,repeat=2)
         if all((G.exponent(psi,u,roots.m)-G.exponent(chi,v,roots.m))%roots.m==0
                for v,psi in K)}
    assert L==K
    # The second doubled argument is constant. Its stabilizer consists of
    # all pure translations, hence contributes no quotient either.
    assert all(z==roots.zero or s in K for s,z in characteristic.items())


def exhaustive_diagonals():
    checked = 0
    for m in (2,4,8,16,32):
        for e in (d for d in (2,4,8,16,32) if d<=m):
            G = Group((e,))
            for a in range(m):
                if e*a%m:
                    continue
                allowed = (m//2)*a%m==0
                try:
                    phases = refinement(G,((a,),),m)
                except ValueError:
                    assert not allowed
                else:
                    assert allowed
                    polar_identity(G,phases,((a,),),m)
                checked += 1
    print(f"{checked} cyclic dyadic diagonals agree exactly with the refinement parity condition")


def proper_support_buffer():
    P = Group((4,))
    H = Group((2,2))
    embed = {(0,):(0,),(1,):(2,)}
    r = Roots(4)
    form = ((2,0),(0,0))
    eta = refinement(H,form,4)
    eta = {x:(a+2*x[1])%4 for x,a in eta.items()}
    edge = lambda x,y: x[0]*y[0]%4
    _,_,raw = realize_buffer(P,P,embed,embed,eta,edge,r)
    assert r.total(raw.values())==r.zero
    char,eta,total = fourier_translate(H,eta,r)
    assert char==(0,1)
    rows,cols,F = realize_buffer(P,P,embed,embed,eta,edge,r)
    assert all(len(row)==2 for row in tuple(rows.values())+tuple(cols.values()))
    assert all(phases==(0,2) for x,phases in rows.items() if x[0]%2)
    assert r.total(F.values())==r.scale(total,4)
    lifted = {(2*x,2*y):v for (x,y),v in eta.items()}
    assert all(a==r.scale(r.phase(lifted[x]),4) if x in lifted else a==r.zero
               for x,a in F.items())
    G = P.join(P)
    assert_zero_quotient(F,G,r,lifted,lambda u,x: pairing(
        form,tuple(k//2 for k in u),tuple(k//2 for k in x),4))
    # Recover the actual centered mixed pairing on the full support.
    for x,y in product(P.points,repeat=2):
        e = lambda u,v: rows[u][0]+cols[v][0]+edge(u,v)
        assert (e(x,y)+e(P.zero,P.zero)-e(x,P.zero)-e(P.zero,y))%4==edge(x,y)
    print("two-letter buffers cancel off a proper H_Z, retain the mixed pairing, and have zero Weyl quotient")
    print(f"  Fourier-corrected packet sum in the (1,i) basis {r.total(F.values())}")


def defect_pairings():
    P = Group((4,4))
    Z = Group((2,2))
    r = Roots(4)
    projection = lambda x: tuple(a%2 for a in x)
    inclusion = lambda x: tuple(2*a for a in x)

    def c_X(x,y):
        return (-x[0]*y[1]-x[1]*y[0])%4

    form = ((0,2),(2,0))
    for x,u in product(P.points,Z.points):
        z = projection(x)
        assert inclusion(z)==P.scale(x,2)
        assert pairing(form,z,u,4)==c_X(x,inclusion(u))
        assert (z[0]*u[1]*2)%4==(x[0]*inclusion(u)[1])%4
        assert pairing(form,z,z,4)*2%4==0
    assert all(projection(inclusion(x))==Z.zero for x in Z.points)
    eta = refinement(Z,form,4)
    emb = {(0,):(0,),(1,):(1,)}
    small = Group((2,))
    _,_,F = realize_buffer(small,small,emb,emb,eta,lambda x,y: 2*x[0]*y[0],r)
    assert r.total(F.values())==r.scale(r.one,8)
    assert_zero_quotient(F,Z,r,Z.points,lambda x,y:pairing(form,x,y,4))
    print("nonprojection defect d=2I on C4^2 gives i*i=d, ii*=0, and adjoint pairings and zero quotient checked")


def even_tuples():
    P = Group((2,2))
    r = Roots(4)
    def value(x):
        a,b = x[:2]
        return r.scale(r.phase(a),1+b)
    T = P.join(P)
    f = {x:value(x) for x in T.points}
    translated = {x:value(T.add(x,(1,1,1,1))) for x in T.points}
    a,b = even_record(P,f,r),even_record(P,translated,r)
    assert a.characteristic!=b.characteristic
    assert a.stabilizer==b.stabilizer and a.classes==b.classes
    assert len(a.stabilizer)==8 and len(set(a.classes.values()))==4
    assert any(r.logarithm(a.characteristic[k]) in (1,3) for k in a.stabilizer)
    assert any(a.epsilon(k,k)==2 for k in a.stabilizer)
    quotient = tuple(sorted(set(a.classes.values())))
    count = 0
    for size in (2,3):
        for short in product(quotient,repeat=size):
            total = T.zero,T.zero
            for s in short:
                total = a.add(total,s)
            if a.classes[total] not in a.representatives:
                continue
            expected = a.tuple_value(short)
            assert b.tuple_value(short)==expected
            for i in range(size):
                for k in a.stabilizer:
                    lifts = list(short)
                    lifts[i] = a.add(short[i],k)
                    assert a.tuple_value(lifts)==expected
                    count += 1
    print(f"{count} even Weyl lift changes preserve the tuple invariant, also after diagonal translation")


def stabilization():
    cases = (
        (2, ((1,0),(0,1)),((0,1),(1,0))),
        (8, ((1,),),((3,),)),
        (8, ((1,2),(2,3)),((0,1),(1,0))),
        (12,((1,),),((5,),)),
        (16,((1,),),((7,),)),
    )
    for m,e,f in cases:
        Q = quaternion_sign(m)
        assert mm(transpose(Q),Q,m)==tuple(tuple((m-1)*x for x in row) for row in identity(4))
        g = blockdiag(*([e]*9+[f]))
        h = blockdiag(*([f]*8+[e,f]))
        S,T = exchange(e,f,m)
        assert gram(S,g,m)==gram(T,h,m)
        concrete = mm(S,inverse_mod(T,m),m)
        assert gram(concrete,g,m)==h
    # Every mod-two coordinate-preserving column has exactly one odd
    # entry. Its norm is 1 modulo 4, never 3. Exhaust the first columns
    # at every size through eight, and verify the unrestricted 4-block map.
    column_count = 0
    for n in range(1,9):
        for x in product((1,3,5,7),*((0,2,4,6),)*(n-1)):
            assert sum(a*a for a in x)%4==1
            column_count += 1
    Q = quaternion_left(1,1,1,0)
    assert gram(Q,identity(4),8)==blockdiag(*([((3,),)]*4))
    assert any(sum(x%2 for x in row)!=1 for row in Q)
    print("eight-copy exchange checked over Z/2, Z/8, Z/12, Z/16, including matrix-valued Gram blocks")
    print(f"{column_count} columns over Z/8 show the mod-two-fixed obstruction for units 1 and 3")


def gram_defect():
    m = 16
    Q = quaternion_left(3,2,2,0)
    assert gram(Q,identity(4),m)==identity(4)
    alpha = Q[0][0]
    beta = tuple(Q[0][1:])
    gamma = tuple(Q[i][0] for i in (1,2,3))
    delta = tuple(tuple(Q[i][j] for j in (1,2,3)) for i in (1,2,3))
    z = gamma
    r = tuple(sum(a*b for a,b in zip(row,gamma))%m for row in delta)
    U = (alpha+sum(a*b for a,b in zip(beta,z)))%m
    d = (1-U*U)%m
    assert U==11 and d==8 and all(x%2==0 for x in r)
    assert d==(2*sum(a*b for a,b in zip(z,r))+sum(a*a for a in r))%m

    def j(x):
        return U*x%m,x%2

    def star(y,t):
        return (U*y+8*t)%m

    complement = set()
    for y,t in product(range(m),range(2)):
        a,b = j(star(y,t))
        k = ((y-a)%m,(t-b)%2)
        assert star(*k)==0
        complement.add(k)
    for x in range(m):
        assert star(*j(x))==x
    assert complement=={(0,0),(8,1)}
    assert (8*8+8)%m==8
    print("mod-16 Gram error 8 realized on a C2 buffer, with a complementary C2 of the same pairing")


def full_matrix_defect():
    """An actual full odd/even-phase product comparison with Q_A nonzero."""
    m = 64
    roots = Roots(m)
    def left_phases(x):
        return (0,0 if x%4 in (0,1) else m//2)
    def right_phases(x):
        return (0,0 if x%4 in (0,3) else m//2)
    def recolor(x,w):
        return (7*x+4*w)%m,(-4*x+7*w)%m

    # First coordinate is the A or B state and the second belongs to W.
    # The two row copies all have full support; the second label on A/B
    # is either a 1 or a cancelling -1 depending only on x mod 4.
    assert gram(((7,4),(-4,7)),identity(2),m)==identity(2)
    assert len({recolor(x,w) for x,w in product(range(m),repeat=2)})==m*m
    for x,w in product(range(m),repeat=2):
        y,v = recolor(x,w)
        assert left_phases(x)==right_phases(y)
    # By the Gram identity the edge exponent x*y+w*v is unchanged.
    # The support coordinate set S is not a coset: S-S generates C64,
    # while exact translation periods are precisely 4*C64.
    support = {x for x in range(m) if x%4 in (0,1)}
    periods = {a for a in range(m) if {(x+a)%m for x in support}==support}
    assert periods==set(range(0,m,4)) and {0,1}<=support
    # K_1 consists of (u,-swap(u)) for u in 4P. In L_1 the dual
    # coordinate plus swap(x) lies in 16P. The second Weyl quotient is zero.
    def quotient_class(x,dual):
        return (x[0]%4,x[1]%4,(dual[0]+x[1])%m,(dual[1]+x[0])%m)

    classes = {
        quotient_class((x,y),((16*a-y)%m,(16*b-x)%m))
        for x,y,a,b in product(range(m),range(m),range(4),range(4))
    }
    assert classes==set(product(range(4),range(4),range(0,m,16),range(0,m,16)))

    # One feedback step: alpha=delta=7, beta=4, gamma=-4.
    z = -4
    r = 7*z
    U = (7+4*z)%m
    d = (1-U*U)%m
    assert U==55 and d==48 and d==(2*z*r+r*r)%m
    assert all(d*x%m in periods for x in range(m))
    representatives = [((x,y),((a-y)%m,(b-x)%m)) for x,y,a,b in sorted(classes)]
    for (x,alpha),(y,beta) in product(representatives,repeat=2):
        alternation = sum(s*t for s,t in zip(x,beta))-sum(s*t for s,t in zip(y,alpha))
        assert (U*U-1)*alternation%m==0
    assert sum(4 for x in range(m) if all(x*y%m==0 for y in range(m)))==4

    # Identify dP with C4 by inclusion a -> 16*a. The map i is then
    # x -> 3*x mod 4 and its adjoint is the inclusion.
    def j(x):
        return U*x%m,3*x%4
    def star(y,t):
        return (U*y+16*t)%m
    complement = set()
    for y,t in product(range(m),range(4)):
        first,second = j(star(y,t))
        complement.add(((y-first)%m,(t-second)%4))
    assert all(star(*j(x))==x for x in range(m))
    assert complement=={(16*a,a) for a in range(4)}
    assert (16*16+48)%m==48

    small = Group((4,))
    H = small.join(small)
    form = ((0,16),(16,0))
    eta = refinement(H,form,m)
    embed = {(a,):(a,) for a in range(4)}
    _,_,F = realize_buffer(small,small,embed,embed,eta,lambda x,y:48*x[0]*y[0],roots)
    assert roots.total(F.values())==roots.scale(roots.one,16)
    assert_zero_quotient(F,H,roots,H.points,lambda x,y:pairing(form,x,y,m))
    print("full 64-coordinate phases give |Q_A|=256, routed defect 48, and matching order-four complement buffers")


if __name__ == "__main__":
    all_fourier_phases()
    exhaustive_diagonals()
    proper_support_buffer()
    defect_pairings()
    even_tuples()
    stabilization()
    gram_defect()
    full_matrix_defect()
