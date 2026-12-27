"""Small exact tests of the section-free loop cut."""

from collections import Counter
from itertools import product

from loop_replays import (
    LoopCut, Schreier, commutator, congruent, decode, encode, free_ball,
    in_relative_ideal, inverse, magnus, multiply_measures, push_cut,
    reduce_word, refinements, substitute,
)
from word_marginals import radius


def abelian(word):
    result = Counter()
    for x in word:
        result[abs(x)] += 1 if x>0 else -1
    return {x:n for x,n in result.items() if n}


def merger_examples():
    q = {1:1,2:2,3:2}
    p = {1:1,2:1,3:1}
    in_q,in_p = LoopCut(q,1), LoopCut(p,1)
    u = (1,-2,3,-1)
    assert decode((1,2,3,1))==u
    assert not substitute(u,q)
    expected = (
        ((1,2),1), ((),-1), ((2,3),1), ((1,3),-1),
        ((),1), ((2,1),-1), ((3,1),1),
    )
    assert in_q.raw(u)==expected
    first,second = in_q.take(u),in_p.take(u)
    assert first==(2,-3) and second==u
    assert abelian(first)=={2:1,3:-1} and abelian(second)=={2:-1,3:1}
    print("At radius one the merger reverses both signed letter counts.")

    in_q,in_p = LoopCut(q,2), LoopCut(p,2)
    u = (2,-1,-3,2,1,-3)
    assert not substitute(u,q)
    first,second = in_q.take(u),in_p.take(u)
    assert first==(-3,2,1,-3,2,-1)
    kernel = Schreier(p)
    difference = reduce_word(first+inverse(second))
    rewritten = kernel.rewrite(difference)
    assert rewritten and kernel.lift(rewritten)==difference
    assert congruent(first,second,2,kernel) and not congruent(first,second,3,kernel)
    assert not any(sum(s for b,s in rewritten if b==a) for a,_ in rewritten)
    assert magnus(rewritten,2)[(((),2),((),3))]==-1
    x,y,z = (0,0,0)
    for generator,sign in rewritten:
        a = sign if generator==((),2) else 0
        b = sign if generator==((),3) else 0
        x,y,z = (x+a)%3,(y+b)%3,(z+x*b)%3
    assert (x,y,z)==(0,0,2)
    print("At radius two a different merger example preserves relative edge counts and fails in nilpotency class two.")
    print("The root Schreier generators for b and c give a nonzero central discrepancy over the field of three elements.")


def short_bases():
    checked = 0
    for q in ({}, {1:1,2:1,3:2}, {1:1,2:1,3:2,4:2}):
        kernel = Schreier(q)
        for n in range(3):
            cut = LoopCut(q,n)
            basis = kernel.short_basis(n)
            used = set()
            for w in free_ball(q,n):
                assert decode(encode(w))==w and len(encode(w))==2*radius(w)
                if not substitute(w,q):
                    rewrite = kernel.rewrite(w)
                    used.update(a for a,_ in rewrite)
                    assert kernel.lift(rewrite)==w and cut.take(w)==w
                    checked += 1
                result = cut.take(w)
                assert not substitute(result,q)
                assert all(a in basis for a,_ in kernel.rewrite(result))
            assert set(basis)==used
            for a in basis:
                w = kernel.generator(a)
                assert radius(w)<=n and kernel.rewrite(w)==((a,1),)
    print(f"The explicit short bases cover exactly the Schreier generators used by {checked} short loops.")
    print("Every enumerated short loop was fixed pointwise.")


def injective_color_maps():
    source = {1:1,2:1,3:2}
    target = {1:7,2:7,3:4,4:4,5:9}
    images = tuple({1:x,2:y,3:z} for x,y,z in product((1,2),(1,2),(3,4)))
    tried = 0
    for n in (1,2):
        C,D = LoopCut(source,n),LoopCut(target,n)
        for u in free_ball(source,3):
            for f in images:
                assert D.take(substitute(u,f))==substitute(C.take(u),f)
                tried += 1
    print(f"All {tried} color-injective squares commute, including maps that merge letters within a fiber.")


def relative_refinements():
    q = {1:1,2:1,3:1,4:2,5:2}
    levels = tuple(refinements(q))
    assert len(levels)==10
    tested, nonzero, congruences = 0,0,0
    for p in levels:
        kernel = Schreier(p)
        differences = [(x,y) for x,y in product(p,repeat=2) if x!=y and p[x]==p[y]]
        for x,y in differences[:3]:
            delta = {(x,):1,(y,):-1}
            assert in_relative_ideal(delta,p,1) and not in_relative_ideal(delta,p,2)
            ell = (x,-y)
            variation = {(x,-y):1,():-1}
            raw = {(5,-4):1}
            loop_power = {():1}
            for d in (1,2,3):
                raw = multiply_measures(raw,delta)
                loop_power = multiply_measures(loop_power,variation)
                cut = LoopCut(q,2 if d<3 else 1)
                for polynomial in (raw,loop_power):
                    assert in_relative_ideal(polynomial,p,d)
                    image = push_cut(polynomial,cut)
                    assert in_relative_ideal(image,p,d)
                    tested += 1
                    nonzero += bool(image)

            a = (5,)+ell+(-5,)
            b = (1,)+ell+(-1,)
            base = (5,1,-4)
            r = ell
            for d in (1,2,3):
                cut = LoopCut(q,2 if d<3 else 1)
                u = reduce_word(r+base)
                assert congruent(u,base,d,kernel)
                assert congruent(cut.take(u),cut.take(base),d,kernel)
                congruences += 1
                if d<3:
                    r = commutator(r,a if d==1 else b)
    assert nonzero>0
    print(f"All {len(levels)} refinements preserve {tested} relative ideal probes and {congruences} relative congruences.")
    print(f"The relative ideal probes include {nonzero} nonzero cut images.")


def absolute_depths():
    q = {1:1,2:2,3:2}
    kernel = Schreier(q)
    a,b,c = (1,),(2,),(3,)
    u2,v2 = commutator(a,b),commutator(b,c)
    u3 = commutator(u2,c)
    cases = (
        (1,2,commutator(u2,v2),((),(1,-2,3,-1),(3,2,-1))),
        (1,3,commutator(u3,commutator(u2,v2)),((),)),
    )
    checks = 0
    for n,d,delta,bases in cases:
        threshold = (2*n+1)*(d-1)+1
        assert delta and congruent(delta,(),threshold)
        cut = LoopCut(q,n)
        short = set(kernel.short_basis(n))
        for v in bases:
            a,b = cut.take(reduce_word(delta+v)),cut.take(v)
            assert congruent(a,b,d,kernel)
            assert all(key in short for key,_ in kernel.rewrite(a+inverse(b)))
            checks += 1
    print(f"All {checks} absolute congruence probes land at the stated depths inside the short free factors.")


def repeated_loops():
    q = {1:1,2:2,3:2}
    kernel = Schreier(q)
    v,w = (1,-2,3,-1),(2,-3)
    m = max(radius(v),radius(w))
    assert m==2 and not substitute(v,q) and not substitute(w,q)
    nontrivial = 0
    for d in (2,3,4):
        n = (d-1)*m
        cut = LoopCut(q,n)
        for u in (reduce_word(v*2),reduce_word(v*3),reduce_word((v+w)*2)):
            result = cut.take(u)
            assert congruent(result,u,d,kernel)
            assert all(key in kernel.short_basis(n) for key,_ in kernel.rewrite(result))
            nontrivial += result!=u
    assert nontrivial>0
    # Both inputs are loops and the discrepancy is a genuine commutator.
    q2 = {1:1,2:1,3:2,4:2}
    low = LoopCut(q2,1)
    u,v = (2,-1),(1,-3,4,-1)
    assert not substitute(u,q2) and not substitute(v,q2)
    combined = low.take(reduce_word(u+v))
    separated = reduce_word(low.take(u)+low.take(v))
    assert combined==(3,-4,2,-1) and separated==(2,-1,3,-4)
    assert congruent(combined,separated,2,Schreier(q2))
    assert not congruent(combined,separated,3,Schreier(q2))
    print("Repeated radius-two loop products preserve the required relative classes at depths two through four.")
    print("The radius-one cut can reverse the order of two short loop outputs and changes their class-two reading.")



if __name__ == "__main__":
    merger_examples()
    short_bases()
    injective_color_maps()
    relative_refinements()
    absolute_depths()
    repeated_loops()
