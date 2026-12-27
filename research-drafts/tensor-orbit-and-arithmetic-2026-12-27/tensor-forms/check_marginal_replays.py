"""Exact tagged and nonabelian tests for Word Marginals."""

from collections import Counter
from itertools import permutations, product
from random import Random

from marginal_replays import (
    Arrow, StringCut, ambient_coordinates, clean, coarsen, counts, extract, extracted_counts,
    finverse, free_reduce, inverse, involution_reduce, linear_cut, orient,
    push_addresses, push_extraction, relift, role_map, shorten, substitute,
    relative_coordinates, section_cut, tag_order, trace, transport_orbit,
)
from word_marginals import radius, reduce_word, truncate


def ltr(color, digit=0):
    return 2*color-1 + digit


def loop(g,y):
    lift = tuple((1 if b>0 else -1)*ltr(abs(b)) for b in g)
    return reduce_word(lift+(ltr(y),-ltr(y,1))+inverse(lift))


def tagged_examples():
    colors = {ltr(b,j):b for b,j in product(range(1,6),range(2))}
    sink = {ltr(b):b for b in range(1,6)} | {ltr(5,1):5}
    identity = dict(zip(range(1,6),range(1,6)))
    rotation = dict(zip(range(1,6),(2,3,1,4,5)))

    def arrow(perm):
        return Arrow(0,1,{x:ltr(perm[b],int(b==5 and x==ltr(5,1))) for x,b in colors.items()},perm)

    arrows = (arrow(identity),arrow(rotation))
    initial = ((1,-2),4)
    orbit = transport_orbit(0,initial,arrows)
    assert {e for i,e in orbit if i==0} == {((1,-2),4),((2,-3),4),((3,-1),4)}
    # Two distinct, genuinely odd ancestor lists, rather than chosen sections.
    a,b = ltr(1),ltr(2)
    detours = (a,-ltr(1,1),a,-b,ltr(2,1),-b)
    w = detours+(ltr(4),-ltr(4,1))+inverse(detours)
    roles = {e for i,e in orbit if i==0}
    orders = {e:tuple(m.get(x,x) for x in tag_order(initial))
              for (i,e),m in orbit.items() if i==0}
    extracted = extract(w,colors,roles,orders)
    assert extracted_counts(extracted) == counts(w,colors)
    assert all(len(tags)==3 for (_,tags),_ in extracted)
    assert len({dict(tags)[1] for (_,tags),_ in extracted}) == 2
    assert len({dict(tags)[2] for (_,tags),_ in extracted}) == 2
    backtracks = 0
    for c in (ltr(1),ltr(2),ltr(4)):
        for i in range(len(w)+1):
            backtracks += 1
            augmented = w[:i]+(c,-c)+w[i:]
            assert extract(augmented,colors,roles,orders) == extracted
    assert counts(relift(extracted),colors) == counts(w,colors)
    print(f"two nontrivial ancestor tags, {backtracks} backtrack insertions, and a three-cycle of roles checked")

    negative_role = ((1,-2,-4),4)
    assert orient(negative_role)[1] == -1
    neg = loop(negative_role[0],4)
    assert extracted_counts(extract(neg,colors,{negative_role})) == counts(neg,colors)
    # The depth-zero truncation sends a negative-oriented edge to a positive one.
    assert truncate({negative_role[0]:1},0) == {():1}
    singleton_words = (neg,substitute(neg,arrows[0].letters))
    corrected = shorten(singleton_words,(colors,sink),arrows,0)
    assert counts(corrected[0],colors) == linear_cut(counts(neg,colors),0)
    print("orientation changes under truncation preserve the original signed column")

    # Both coarsenings kill the same commutator for different reasons.
    u,v = (1,-2),(2,-3)
    long = reduce_word(u+v+inverse(u)+inverse(v))
    pi = ({1:1,2:1,3:2,4:3,5:4}, {1:1,2:2,3:2,4:3,5:4})
    assert len(long)>2 and all(substitute(long,p)==() for p in pi)
    long_role = (long,4)
    long_orbit = transport_orbit(0,long_role,arrows)
    # Use just this long role, plus a genuine nonzero sink loop at color 5:
    # rotating the other colors then identifying each fiber erases it.
    source = reduce_word(loop(long,4)+loop((),5))
    target = substitute(source,arrows[0].letters)
    assert target and target == substitute(source,arrows[1].letters)
    assert len(long_orbit)==6
    for a0 in arrows:
        at_source = extract(source,colors,{e for i,e in long_orbit if i==0})
        at_target = extract(target,sink,{e for i,e in long_orbit if i==1})
        assert push_extraction(at_source,a0) == at_target

    short = shorten((source,target),(colors,sink),arrows,1)
    assert all(substitute(short[0],a.letters)==short[1] for a in arrows)
    for original,result,q in zip((source,target),short,(colors,sink)):
        recorded = counts(result,q)
        assert recorded == linear_cut(counts(original,q),1)
        assert all(radius(e[0])<=1 for e,_ in recorded)
        for p in pi:
            assert coarsen(recorded,p) == coarsen(counts(original,q),p)
    print("two distinct coarsenings keep their prescribed columns after exact common short re-lift")


def inv_words(alphabet,max_length):
    yield ()
    layer = [()]
    for _ in range(max_length):
        layer = [w+(a,) for w in layer for a in alphabet if not w or w[-1]!=a]
        yield from layer


def all_strings(alphabet,l):
    return (word for n in range(l+1) for word in product(alphabet,repeat=n))


def abelian_formula(g,l):
    n,i = divmod(l,2)
    a = len(g)//2
    polys = [Counter() for _ in range(l+1)]
    polys[0][()] = 1
    for j,y in enumerate(g):
        for d in range(min(j+1,l),0,-1):
            for q,c in polys[d-1].items():
                polys[d][involution_reduce(q+(y,))] += (-1)**j*c
    result = Counter()
    for e in range(n+1):
        # generalized binomial coefficient for all integral exponents
        c = 1
        for k in range(e):
            c = c*(n-a-k)//(k+1)
        for w,m in polys[l-2*e].items():
            result[w] += (-1)**(n+e)*c*m
    return clean(result)


def ambient_address(g,a,parity,origin=0):
    even = involution_reduce(g+((origin,) if parity else ()))
    prefix = free_reduce(((0,x),(-1)**i) for i,x in enumerate(even) if x != 0)
    return prefix+(((1,a),1),)+finverse(prefix)


def ambient(word,parity):
    out = []
    for (g,a),sign in word:
        block = ambient_address(g,a,parity)
        out.extend(block if sign>0 else finverse(block))
    return free_reduce(out)


def magnus(w,degree):
    out = {():1}
    for x,sign in w:
        nxt = Counter(out)
        for prefix,c in out.items():
            stop = min(degree-len(prefix),1 if sign>0 else degree)
            for k in range(1,stop+1):
                nxt[prefix+(x,)*k] += c*sign**k
        out = clean(nxt)
    return out


def d8_product(a,b):
    r,s = a
    t,u = b
    return (r+(-1)**s*t)%4, (s+u)%2


def d8_inverse(a):
    r,s = a
    return (-(-1)**s*r)%4,s


def q8_product(a,b):
    i,s = a
    j,t = b
    if not i or not j:
        return i+j,(s+t)%2
    if i==j:
        return 0,(s+t+1)%2
    change = int((i,j) not in ((1,2),(2,3),(3,1)))
    return 6-i-j,(s+t+change)%2


def q8_inverse(a):
    i,s = a
    return i,(s+bool(i))%2


def evaluate(w,assignment,identity,times,invert):
    result = identity
    for letter,s in w:
        a = assignment[letter]
        result = times(result,a if s>0 else invert(a))
    return result


def finite_class_two(original,reduced):
    generators = sorted({x for w in (original,reduced) for x,_ in w})
    assert len(generators)<=3
    elements = tuple(product(range(4),range(2)))
    for args in (((0,0),d8_product,d8_inverse),((0,0),q8_product,q8_inverse)):
        for assignments in product(elements,repeat=len(generators)):
            values = dict(zip(generators,assignments))
            assert evaluate(original,values,*args) == evaluate(reduced,values,*args)


def distinguishes_s3(original,reduced):
    generators = sorted({x for word in (original,reduced) for x,_ in word})
    elements = tuple(permutations(range(3)))

    def multiply(p,q):
        return tuple(p[q[i]] for i in range(3))

    def invert(p):
        return tuple(p.index(i) for i in range(3))

    args = (elements[0],multiply,invert)
    for values in product(elements,repeat=len(generators)):
        reading = dict(zip(generators,values))
        if evaluate(original,reading,*args) != evaluate(reduced,reading,*args):
            return True
    return False


def check_cuts():
    Y = (0,1,2)
    count = 0
    differences = 0
    s3_witness = False
    maps = tuple(dict(zip(Y,p)) for p in product(Y,repeat=len(Y)))
    for l in range(4):
        cut = StringCut(l)
        if l:
            for y,w in product(Y,all_strings(Y,l)):
                start = (((w,"x"),1),)
                assert cut.action(y,cut.action(y,start)) == start
        for w in inv_words(Y,6):
            if len(w)%2 != l%2:
                continue
            generator = ((w,"x"),1)
            image = cut.generator(generator[0])
            assert all(len(v)<=l and set(v)<=set(w) and tag=="x" for (v,tag),_ in image)
            assert cut.cut(image)==image
            if len(w)<=l:
                assert image == (generator,)
            counts_ = Counter()
            for (v,_),s in image:
                counts_[v]+=s
            assert clean(counts_) == abelian_formula(w,l)
            left,right = ambient((generator,),l%2),ambient(image,l%2)
            assert magnus(left,l)==magnus(right,l)
            differences += left!=right
            count+=1
            for f in maps:
                assert push_addresses(image,f,{"x":"y"}) == cut.cut(push_addresses((generator,),f,{"x":"y"}))
                assert push_addresses(image,f,{"x":None}) == ()
            if l==2:
                finite_class_two(left,right)
                s3_witness |= left!=right and not s3_witness and distinguishes_s3(left,right)
    assert differences>0 and s3_witness
    print(f"{count} short/long address replays with exact involutions, all 27 color maps, abelian cuts, and Magnus agreement")
    print("every D8 and Q8 assignment checked at length two, with an S3 distinction as a negative control")


def deterministic_loops():
    rng = Random(292743)
    colors = {ltr(b,j):b for b,j in product(range(1,4),range(2))}
    identity = dict(zip(range(1,4),range(1,4)))
    collapse = Arrow(0,1,{x:ltr(b) for x,b in colors.items()},identity)
    color_letters = (1,-1,2,-2,3,-3)
    sampled = [()]
    for a,b,c,d in product((1,-1,2,-2,3,-3,4,-4),repeat=4):
        word = (a,b,c,d)
        if reduce_word(word)==word and not substitute(word,colors):
            sampled.append(word)
    for _ in range(96):
        chunks = [loop(reduce_word(rng.choices(color_letters,k=rng.randrange(7))),
                       rng.randrange(1,4)) for _ in range(rng.randrange(1,6))]
        sampled.append(reduce_word(x for w in chunks for x in w))
    for w in sampled:
        layers = {}
        for e,_,_ in trace(w,colors):
            near,epsilon = orient(e)
            layers.setdefault((len(near),epsilon),set()).add(e)
        result = Counter()
        for roles in layers.values():
            factor_word = extract(w,colors,roles)
            result.update(extracted_counts(factor_word))
            assert extracted_counts(factor_word) == counts(relift(factor_word),colors)
            assert not push_extraction(factor_word,collapse)
        assert clean(result)==counts(w,colors)
    print(f"{len(sampled)} deterministic reduced loops replayed on complete depth/orientation layers")


def commutator(a,b):
    return free_reduce(a+b+finverse(a)+finverse(b))


def ambient_tag(a):
    return (((1,a),1),)


def ambient_color(y):
    return (((0,y),1),)


def relative_depth():
    f = {0:0,1:1,2:1}
    h = {"a":"m","b":"m","c":None,"d":"d"}
    tag_difference = ambient_tag("a")+finverse(ambient_tag("b"))
    color_difference = ambient_color(1)+finverse(ambient_color(2))
    other_color = ambient_color(1)
    pool = (
        color_difference,
        tag_difference,
        ambient_tag("c"),
        other_color+ambient_tag("c")+finverse(other_color),
        ambient_tag("d")+tag_difference+finverse(ambient_tag("d")),
    )

    probes, nontrivial = 0,0
    for l,d in ((0,3),(1,3),(2,2),(3,2)):
        parity = l%2
        cut = StringCut(l)
        short = tuple((g,a) for g in inv_words(tuple(f),l) if len(g)%2==parity for a in h)
        D = (l+1)*(d-1)+1
        for initial in (tag_difference,ambient_tag("c")):
            for ids in product(range(len(pool)),repeat=3):
                w = initial
                for k in range(D-1):
                    w = commutator(w,pool[ids[k%3]])
                addressed = ambient_coordinates(w,parity)
                assert ambient(addressed,parity)==w
                assert push_addresses(addressed,f,h)==()
                reduced = cut.cut(addressed)
                assert push_addresses(reduced,f,h)==()
                schreier = relative_coordinates(reduced,short,f,h)
                assert magnus(schreier,d-1) == {():1}
                probes += 1
                nontrivial += bool(schreier)
    assert nontrivial
    print(f"{probes} relative depth commutators checked in the Schreier kernel, {nontrivial} with nontrivial images")


def restricted_tags():
    # Tags consist of a global bit and optional individually marked colors.
    # The merge forgets local marks. Both merge and permutation therefore
    # commute with restriction, for the corresponding prescribed tag maps.
    original = (((0,1,2,1,0,2),(1,frozenset({0,2}))),1)
    word = (original,((original[0][0],(0,frozenset({1}))),-1))
    cut = StringCut(2)

    def restrict(w):
        return free_reduce(((g,(flag,marks & set(g))),s) for (g,(flag,marks)),s in w)

    def push(w,colors,forget):
        image = []
        for (g,(flag,marks)),s in w:
            if not flag and forget:
                continue
            g = involution_reduce(colors[x] for x in g)
            marks = frozenset() if forget else frozenset(colors[x] for x in marks)
            image.append(((g,(flag,marks)),s))
        return restrict(image)

    for colors,forget in (({0:1,1:2,2:0},False),({0:0,1:0,2:1},True)):
        assert push(restrict(cut.cut(word)),colors,forget) == restrict(cut.cut(push(word,colors,forget)))
    assert all(marks<=set(g) for (g,(_,marks)),_ in restrict(cut.cut(word)))
    print("tag restrictions commute with color return, color merger, and deletion")


def chosen_sections():
    colors = {1:1,2:1,3:1,4:2,5:2,6:2}
    sections = {1:(1,-2,3),2:(4,-5,6)}
    x = (1,)+inverse(sections[1])
    for prefix in ((),sections[1],sections[2],sections[1]+inverse(sections[2])):
        fixed = reduce_word(prefix+x+inverse(prefix))
        assert section_cut(fixed,colors,sections,1)==fixed
    far = sections[1]*3+sections[2]
    loop = reduce_word(far+x+inverse(far))
    short = section_cut(loop,colors,sections,1)
    assert short!=loop and substitute(short,colors)==()
    assert section_cut(short,colors,sections,1)==short
    difference = reduce_word(short+inverse(loop))
    assert magnus(tuple((abs(a),1 if a>0 else -1) for a in difference),2)=={():1}
    rename = {1:6,2:5,3:4,4:3,5:2,6:1}
    transport = {1:2,2:1}
    new_colors = {rename[a]:transport[b] for a,b in colors.items()}
    new_sections = {transport[b]:substitute(w,rename) for b,w in sections.items()}
    assert section_cut(substitute(loop,rename),new_colors,new_sections,1)==substitute(short,rename)
    print("odd-word sections fix the short Schreier generators and preserve class-two readings")


def simultaneous_exact():
    f = {0:0,1:1,2:1}
    h = {"a":"m","b":"m","c":None}
    perm = {0:2,1:0,2:1}
    word = (
        (((0,1,2,1,2,0),"a"),1),
        (((2,1,0,1),"b"),-1),
        (((0,1,2,0),"c"),1),
    )
    cut = StringCut(2)
    v = push_addresses(word,f,h)
    w = push_addresses(word,perm,{"a":"b","b":"a","c":"c"})
    assert cut.cut(v)==push_addresses(cut.cut(word),f,h)
    assert cut.cut(w)==push_addresses(cut.cut(word),perm,{"a":"b","b":"a","c":"c"})
    assert cut.cut(word + finverse(w)) == free_reduce(cut.cut(word)+finverse(cut.cut(w)))
    c0 = (((),"m"),1)
    c1 = (((0,1),"m"),1)
    error = commutator((c0,),(c1,))
    alternative = free_reduce(error+v)
    assert magnus(free_reduce(cut.cut(alternative)+finverse(cut.cut(v))),1)=={():1}
    print("one tuple preserves two exact comparisons and a simultaneous depth-two coset")


if __name__ == "__main__":
    tagged_examples()
    deterministic_loops()
    check_cuts()
    relative_depth()
    restricted_tags()
    chosen_sections()
    simultaneous_exact()
