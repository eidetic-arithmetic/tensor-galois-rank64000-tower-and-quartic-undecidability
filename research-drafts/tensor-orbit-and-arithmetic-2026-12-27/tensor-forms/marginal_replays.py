"""Tagged loop extraction and nonabelian marginal retractions."""

from collections import Counter
from dataclasses import dataclass
from functools import cache

from word_marginals import reduce_word, truncate


def inverse(w):
    return tuple(-x for x in reversed(w))


def substitute(w, table):
    return reduce_word((1 if x > 0 else -1) * table[abs(x)] for x in w)


def trace(w, colors):
    """Yield (directed edge, sign, actual letter) in the color Cayley tree."""
    prefix = ()
    for x in w:
        sign = 1 if x > 0 else -1
        y = colors[abs(x)]
        endpoint = reduce_word(prefix + (sign*y,))
        yield (prefix if sign > 0 else endpoint, y), sign, abs(x)
        prefix = endpoint
    if prefix:
        raise ValueError("expected a loop in the color tree")


def counts(w, colors):
    out = Counter()
    for e, sign, x in trace(w, colors):
        out[e,x] += sign
    return clean(out)


def clean(values):
    return {a: b for a, b in values.items() if b}


def odd_join(left, right):
    """Zip two alternating odd words on disjoint tuple coordinates."""
    pieces = []
    for a, sign in left:
        block = [(a | b, s) for b, s in right]
        pieces.extend(block if sign > 0 else finverse(block))
    return free_reduce(pieces)


def free_reduce(word):
    """Free reduction on generic signed generator pairs."""
    out = []
    for x, sign in word:
        if out and out[-1] == (x, -sign):
            out.pop()
        else:
            out.append((x, sign))
    return tuple(out)


def finverse(word):
    return tuple((x, -sign) for x, sign in reversed(word))


def alternating(letters):
    return tuple((x, (-1)**i) for i,x in enumerate(letters))


def orient(edge):
    g,y = edge
    end = reduce_word(g+(y,))
    return (g,1) if len(g)<len(end) else (end,-1)


def tag_order(edge):
    g,y = edge
    return tuple(dict.fromkeys((y,) + tuple(map(abs,g))))


def ancestor_anchors(edge):
    near,_ = orient(edge)
    tags = {}
    for i, c in enumerate(near):
        tags.setdefault(abs(c), (near[:i] if c > 0 else near[:i+1], abs(c)))
    return tags


def extract(w, colors, roles, orders=None):
    """Produce a reduced word in the role-indexed free product.

    Each generator stores its role, and a tuple letter as a set of
    (color, actual letter) coordinates. Factor words have even parity.
    """
    orders = {} if orders is None else orders
    paths = {e: ancestor_anchors(e) for e in roles}
    agendas = {
        e: tuple((b, paths[e][b]) for b in orders.get(e, tag_order(e))[1:])
        for e in roles
    }
    followed = {m: [] for agenda in agendas.values() for _,m in agenda}
    out = []
    current = None
    for e,sign,x in trace(w,colors):
        if e in agendas:
            y = e[1]
            tagged = ((frozenset(((y,x),)), 1),)
            for b,m in agendas[e]:
                if len(followed[m]) % 2 != 1:
                    raise ValueError("ancestor path did not have odd crossing count")
                tagged = odd_join(tagged, alternating(frozenset(((b,z),)) for z in followed[m]))
            outward = sign == orient(e)[1]
            if outward:
                if current is not None:
                    raise ValueError("roles must have a common depth")
                current = e
            elif current != e:
                raise ValueError("unpaired return")
            else:
                current = None
            out.extend(((e,a),s) for a,s in (tagged if outward else finverse(tagged)))
        if e in followed:
            followed[e].append(x)
    assert current is None
    return free_reduce(out)


def extracted_counts(word):
    out = Counter()
    for (e, a), sign in word:
        out[e,dict(a)[e[1]]] += sign * orient(e)[1]
    return clean(out)


def relift(word):
    """Realize the tagged column counts of one oriented role family."""
    orientations = {orient(e)[1] for (e,_),_ in word}
    if len(orientations)>1:
        raise ValueError("re-lift separately by orientation")
    first, second = [], []
    for (e,a),sign in word:
        g,y = e
        tags = dict(a)
        path = tuple((1 if b > 0 else -1)*tags[abs(b)] for b in g)
        extended = path+(tags[y],)
        first.extend(extended if sign > 0 else inverse(extended))
        second.extend(path if sign > 0 else inverse(path))
    loop = reduce_word(first + list(inverse(second)))
    return inverse(loop) if -1 in orientations else loop


@dataclass(frozen=True)
class Arrow:
    source: int
    target: int
    letters: dict
    colors: dict


def role_map(edge, colors):
    g,y = edge
    return substitute(g,colors),colors[y]


def transport_orbit(i, edge, arrows):
    """All roles, with a chosen transport from the initial role."""
    queue = [(i,edge)]
    transports = {(i,edge): {}}
    while queue:
        s,e = queue.pop(0)
        for a in arrows:
            moves = []
            if a.source == s:
                moves.append((a.target,a.colors))
            if a.target == s:
                moves.append((a.source,{v:k for k,v in a.colors.items()}))
            for t,m in moves:
                destination = (t,role_map(e,m))
                previous = transports[s,e]
                r = {b:m[previous.get(b,b)] for b in tag_order(edge)}
                if destination not in transports:
                    transports[destination] = r
                    queue.append(destination)
                elif destination != (i,edge):
                    assert transports[destination] == r
                else:
                    assert all(b == c for b,c in r.items())
    return transports


def push_extraction(word, arrow):
    return free_reduce(((role_map(e,arrow.colors),
                         frozenset((arrow.colors[b],arrow.letters[x]) for b,x in a)),s)
                       for (e,a),s in word)


def project_roles(word, mapping):
    out = []
    for (e,a),s in word:
        target = mapping[e]
        keep = set(tag_order(target))
        out.append(((target,frozenset((b,x) for b,x in a if b in keep)),s))
    return free_reduce(out)


def linear_cut(values, n):
    result = Counter()
    for (e,x),c in values.items():
        g,y = e
        for h,k in truncate({g:1},n).items():
            result[(h,y),x] += c*k
    return clean(result)


def coarsen(values, colors):
    result = Counter()
    for (e,x),n in values.items():
        result[role_map(e,colors),x] += n
    return clean(result)


def shorten(words, color_tables, arrows, n):
    """Realize the canonical first-layer truncation with exact compatible loops."""
    supports = set()
    for i,w in enumerate(words):
        supports.update((i,e) for e,_,_ in trace(w,color_tables[i]))
    output = [() for _ in words]
    visited = set()
    while supports - visited:
        i,edge = min(supports-visited)
        orbit = transport_orbit(i,edge,arrows)
        visited.update(orbit)
        roles = [{e for j,e in orbit if j == k} for k in range(len(words))]
        orders = [{e:tuple(transport.get(b,b) for b in tag_order(edge))
                   for (j,e),transport in orbit.items() if j == k} for k in range(len(words))]
        extracted = tuple(extract(w,q,E,order) for w,q,E,order in zip(words,color_tables,roles,orders))
        for arrow in arrows:
            assert push_extraction(extracted[arrow.source],arrow) == extracted[arrow.target]
        g,y = edge
        for h,c in sorted(truncate({g:1},n).items()):
            c *= orient(edge)[1] * orient((h,y))[1]
            maps = [{e:role_map((h,y),{b:transport.get(b,b) for b in tag_order(edge)})
                     for (j,e),transport in orbit.items() if j == k} for k in range(len(words))]
            for k,(word,m) in enumerate(zip(extracted,maps)):
                short = relift(project_roles(word,m))
                term = short if c > 0 else inverse(short)
                output[k] = reduce_word(output[k]+term*abs(c))
    return tuple(output)


def involution_reduce(w):
    out = []
    for x in w:
        if out and out[-1] == x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


@dataclass(frozen=True)
class StringCut:
    length: int

    def __post_init__(self):
        if type(self.length) is not int or self.length < 0:
            raise ValueError("the truncation length must be a nonnegative integer")

    @cache
    def image(self,y,w):
        """T_y on one generator in the full string basis."""
        word,tag = w

        def sym(z, sign=1):
            return ((z,tag),sign)

        def aux(v):
            if not v:
                return (sym(()),)
            return (sym((y,y)+v[1:]),sym((y,)+v[1:],-1),sym(v))

        if not word:
            return (sym((y,)),)
        tail = word[1:]
        if len(word) < self.length:
            return free_reduce(aux(tail)+(sym((y,y)+tail,-1),sym((y,)+word)))
        return free_reduce(aux(tail)+(sym((y,)+tail,-1),sym(word)))

    def action(self,y,w):
        return free_reduce(letter for a,sign in w
                           for letter in (self.image(y,a) if sign>0 else finverse(self.image(y,a))))

    @cache
    def travel(self,g,a):
        if not g:
            return ((((),a),1),)
        return self.action(g[0],self.travel(g[1:],a))

    def _rho_word(self,w):
        return free_reduce(letter for a,s in w
                           for letter in (self.rho(a) if s>0 else finverse(self.rho(a))))

    @cache
    def rho(self,key):
        word,a = key
        reduced = involution_reduce(word)
        if reduced != word:
            return (((reduced, a), 1),) if len(word) % 2 == self.length % 2 else ()
        if not word:
            return ((key,1),) if self.length % 2 == 0 else ()
        changed = self.travel(word,a)
        j, = (i for i,(w,s) in enumerate(changed) if w == key and s == 1)
        middle = ((key,1),) if len(word)%2 == self.length%2 else ()
        return free_reduce(finverse(self._rho_word(changed[:j]))+middle+
                           finverse(self._rho_word(changed[j+1:])))

    @cache
    def generator(self,key):
        g,a = key
        if len(g)%2 != self.length%2:
            raise ValueError("address parity must agree with the truncation length")
        if self.length == 0:
            return ((((),a),1),)
        return self._rho_word(self.travel(involution_reduce(g),a))

    def cut(self,w):
        return free_reduce(letter for g,s in w
                           for letter in (self.generator(g) if s>0 else finverse(self.generator(g))))


def push_addresses(word, colors, tags):
    return free_reduce(((involution_reduce(colors[x] for x in g), tags[a]),s)
                       for (g,a),s in word if tags[a] is not None)


def ambient_coordinates(word,parity,base=0):
    """Schreier rewrite from E(Y)*F(A) into addressed tag generators.

    Ambient letters are (0,y) for the even generator y* and (1,a) for
    a tag. In odd parity the address is the even prefix followed by *.
    """
    prefix = ()
    out = []
    for (kind,x),sign in word:
        if kind == 0:
            prefix = involution_reduce(prefix+((x,base) if sign>0 else (base,x)))
        else:
            g = involution_reduce(prefix+((base,) if parity else ()))
            out.append(((g,x),sign))
    if prefix:
        raise ValueError("ambient word is not in the tag normal closure")
    return free_reduce(out)


def relative_coordinates(word, generators, colors, tags):
    """Schreier rewrite in the kernel of a letter/deletion map of address groups."""
    def letter(x):
        g,a = x
        return None if tags[a] is None else (involution_reduce(colors[y] for y in g),tags[a])

    section = {}
    for x in generators:
        y = letter(x)
        if y is not None:
            section.setdefault(y,x)
    prefix = ()
    out = []
    for x,s in word:
        y = letter(x)
        if y is not None and s<0:
            prefix = free_reduce(prefix+((y,s),))
        if y is None or section[y]!=x:
            out.append(((prefix,x),s))
        if y is not None and s>0:
            prefix = free_reduce(prefix+((y,s),))
    if prefix:
        raise ValueError("addressed word is not in the relative kernel")
    return free_reduce(out)


def section_cut(word,colors,sections,n):
    """The section-based C_n construction for ordinary free color words."""
    embedded = []
    for x in word:
        a = abs(x)
        image = (((1,a),1),((0,colors[a]),1))
        embedded.extend(image if x>0 else finverse(image))
    addressed = ambient_coordinates(embedded,0)
    short = StringCut(2*n).cut(addressed)

    def p_tag(a):
        return reduce_word((a,)+inverse(sections[colors[a]]))

    lifted = []
    for (g,a),s in short:
        prefix = tuple((1 if i%2==0 else -1)*x for i,x in enumerate(g) if x)
        path = tuple(z for x in prefix
                     for z in (sections[x] if x>0 else inverse(sections[-x])))
        block = path+p_tag(a)+inverse(path)
        lifted.extend(block if s>0 else inverse(block))
    return reduce_word(lifted)
