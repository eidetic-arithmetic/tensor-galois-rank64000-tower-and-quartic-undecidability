"""Section-free loop cuts and explicit short Schreier bases."""

from dataclasses import dataclass
from functools import cache
from itertools import product

from marginal_replays import StringCut, finverse, free_reduce, inverse, involution_reduce, substitute
from word_marginals import reduce_word, to_tensor


def encode(word):
    """Encode a free group word by its reduced even involution string."""
    return involution_reduce(
        a for x in word for a in ((x,0) if x>0 else (0,-x))
    )


def decode(word):
    if len(word)%2:
        raise ValueError("expected an even involution string")
    return reduce_word((-1)**i*a for i,a in enumerate(word) if a)


def involution_ball(letters, limit):
    """All reduced strings on given involutions through this length."""
    layer = [()]
    yield ()
    for _ in range(limit):
        layer = [w+(x,) for w in layer for x in letters if not w or w[-1]!=x]
        yield from layer


def free_ball(letters, n):
    """The radius ball for the generators xy^-1."""
    for word in involution_ball((0,)+tuple(sorted(letters)),2*n):
        if len(word)%2==0:
            yield decode(word)


class LoopCut:
    """Cut an input F(X) word into L[n] using a single auxiliary letter."""

    def __init__(self, colors, n):
        self.colors = dict(colors)
        self.cut = StringCut(2*n)

    @cache
    def raw(self, word):
        """The reduced formal address word before branch evaluation."""
        address = encode(word)
        if len(address)<=self.cut.length:
            return ((address,1),)
        return tuple((v,sign) for (v,_),sign in self.cut.generator((address,"loop")))

    def take(self, word):
        return reduce_word(
            letter for v,sign in self.raw(tuple(word))
            for w in (decode(v),) if not substitute(w,self.colors)
            for letter in (w if sign>0 else inverse(w))
        )


@dataclass
class Schreier:
    """Basis of a color kernel from one tree edge over each base edge."""

    colors: dict

    def __post_init__(self):
        self.colors = dict(self.colors)
        self.representatives = {}
        for x,y in sorted(self.colors.items()):
            self.representatives.setdefault(y,x)

    def generator(self, key):
        g,x = key
        y = self.colors[x]
        if self.representatives[y]==x:
            raise ValueError("a chosen tree edge is not a Schreier generator")
        end = reduce_word(g+(y,))
        return reduce_word(substitute(g,self.representatives)+(x,)+
                           inverse(substitute(end,self.representatives)))

    def rewrite(self, word):
        g = ()
        out = []
        for x in word:
            a = abs(x)
            y = self.colors[a]
            if x>0:
                anchor = g
                g = reduce_word(g+(y,))
            else:
                g = reduce_word(g+(-y,))
                anchor = g
            if a!=self.representatives[y]:
                out.append(((anchor,a),1 if x>0 else -1))
        if g:
            raise ValueError("the word does not lie in the color kernel")
        return free_reduce(out)

    def lift(self, word):
        return reduce_word(x for key,s in word for w in (self.generator(key),)
                           for x in (w if s>0 else inverse(w)))

    def short_basis(self, n):
        """Enumerate the indicated non-tree edges in the subdivided graph."""
        basis = []
        for left in involution_ball((0,)+tuple(sorted(self.representatives)),n):
            if len(left)%2:
                continue
            g = decode(left)
            for x,y in sorted(self.colors.items()):
                if self.representatives[y]==x:
                    continue
                right = involution_reduce(left+(y,))
                if min(len(left),len(right))<=n-1:
                    basis.append((g,x))
        return tuple(basis)


def commutator(a,b):
    return reduce_word(a+b+inverse(a)+inverse(b))


def magnus(word, depth):
    """Truncated ordinary Magnus expansion in a generic signed free basis."""
    terms = {():1}
    for generator, sign in word:
        result = dict(terms)
        for w,c in terms.items():
            cap = min(depth-len(w),1 if sign>0 else depth)
            for j in range(1,cap+1):
                z = w+(generator,)*j
                s = result.get(z,0)+c*sign**j
                if s:
                    result[z]=s
                else:
                    result.pop(z,None)
        terms = result
    return terms


def congruent(u,v,d,schreier=None):
    diff = reduce_word(u+inverse(v))
    if schreier is None:
        marked = tuple((abs(x),1 if x>0 else -1) for x in diff)
    else:
        try:
            marked = schreier.rewrite(diff)
        except ValueError:
            return False
    return magnus(marked,d-1)=={():1}


def multiply_measures(a,b):
    out = {}
    for u,v in product(a,b):
        w = reduce_word(u+v)
        c = out.get(w,0)+a[u]*b[v]
        if c:
            out[w]=c
        else:
            out.pop(w,None)
    return out


def push_cut(measure,cut):
    out = {}
    for u,c in measure.items():
        w = cut.take(u)
        d = out.get(w,0)+c
        if d:
            out[w]=d
        else:
            out.pop(w,None)
    return out


def in_relative_ideal(measure,q,d):
    """Exact ideal membership via the relative tensor-slot basis."""
    reps = Schreier(q).representatives
    lower = {}
    for tensor, n in to_tensor(measure).items():
        terms = {((),0):n}
        for x in tensor:
            chosen = reps[q[x]]
            new = {}
            for (w,k),c in terms.items():
                new[w+(chosen,),k] = c
                if x!=chosen and k+1<d:
                    new[w+(x,),k+1] = c
            terms = new
        for key,n in terms.items():
            c = lower.get(key,0)+n
            if c:
                lower[key]=c
            else:
                lower.pop(key,None)
    return not lower


def partitions(size):
    """Restricted-growth strings for all partitions of an ordered set."""
    if not size:
        yield ()
        return
    for previous in partitions(size-1):
        for i in range(max(previous,default=-1)+2):
            yield previous+(i,)


def refinements(q):
    fibers = {}
    for x,y in sorted(q.items()):
        fibers.setdefault(y,[]).append(x)
    for choices in product(*(tuple(partitions(len(group))) for group in fibers.values())):
        p = {}
        top = 0
        for fiber,split in zip(fibers.values(),choices):
            for x,j in zip(fiber,split):
                p[x] = top+j+1
            top += 1+max(split)
        yield p
