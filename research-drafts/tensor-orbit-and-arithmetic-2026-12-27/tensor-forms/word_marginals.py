"""Integral coordinates and the finite solver of Word Marginals, §§1–2.

Group words are tuples of signed one-based letters. Tensor words are
positive tuples. A substitution lists the image of each letter, using
zero for deletion. The sparse scalar routines accept integer coefficients.
The solver takes vector coefficients as integer tuples and includes sums
and intersections of ordered kernel ideal products.
"""
from dataclasses import dataclass
from functools import cache
from itertools import combinations, product

import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def _add(a, w, n):
    total = a.get(w, 0) + n
    if total:
        a[w] = total
    else:
        a.pop(w, None)


def reduce_word(word):
    result = []
    for x in word:
        if not x:
            continue
        if result and result[-1] == -x:
            result.pop()
        else:
            result.append(x)
    return tuple(result)


def radius(word):
    """Distance in the generators x y^-1, with x=1 or y=1 allowed."""
    w = reduce_word(word)
    return len(w) - sum(a > 0 > b for a, b in zip(w, w[1:]))


def push(measure, substitution):
    result = {}
    for w, c in measure.items():
        t = reduce_word((1 if x > 0 else -1) * substitution[abs(x) - 1] for x in w)
        _add(result, t, c)
    return result


def to_tensor(measure, depth=None):
    """Coordinates through a given degree, or the entire finite expansion."""
    result = {}
    for word, c in measure.items():
        partial = {(): c}
        for x in reduce_word(word):
            j = abs(x)
            nxt = partial.copy()
            for w, n in partial.items():
                if depth is None or len(w) + 1 <= depth:
                    _add(nxt, w + (j,), n if x > 0 else -n)
                if depth is None or len(w) + 2 <= depth:
                    if (len(w) % 2 == 1) == (x > 0):
                        _add(nxt, w + (j, j), n)
            partial = nxt
        for w, n in partial.items():
            _add(result, w, n)
    return result


def from_tensor(tensor):
    result = {}
    for w, c in tensor.items():
        partial = {(): c}
        for i, x in enumerate(w):
            sign = (-1) ** i
            nxt = {}
            for u, n in partial.items():
                _add(nxt, u, -sign * n)
                _add(nxt, reduce_word(u + (sign * x,)), sign * n)
            partial = nxt
        for u, n in partial.items():
            _add(result, u, n)
    return result


def tensor_product(first, second):
    """Group-ring multiplication in the alternating basis."""
    result = {}
    for u, a in first.items():
        for v, b in second.items():
            _add(result, u + v, a * b)
            if len(u) % 2:
                for i, x in enumerate(v):
                    _add(result, u + v[:i] + (x,) + v[i:], a * b * (-1) ** i)
    return result


def truncate(measure, n):
    return from_tensor(to_tensor(measure, 2 * n))


def _smith(matrix):
    if min(matrix.shape) == 0:
        return matrix, sp.eye(matrix.rows), sp.eye(matrix.cols)
    domain = DomainMatrix.from_Matrix(matrix).convert_to(sp.ZZ)
    return tuple(a.to_Matrix() for a in smith_normal_decomp(domain))


def _kernel(matrix):
    diagonal, _, right = _smith(matrix)
    return right[:, sum(x != 0 for x in diagonal.diagonal()) if min(matrix.shape) else 0:]


def _columns(length, cols):
    cols = list(cols)
    return sp.Matrix.hstack(*(sp.Matrix(c) for c in cols)) if cols else sp.zeros(length, 0)


def _integer(matrix):
    if any(x.is_Integer is not True for x in matrix):
        raise ValueError("expected integral data")
    return matrix


def _letters(s):
    return range(1, s + 1)


@dataclass(frozen=True)
class Ordered:
    """Ordered(*substitutions) specifies I_f1 ... I_fa, including deletions."""
    maps: tuple

    def __init__(self, *maps):
        object.__setattr__(self, 'maps', tuple(tuple(f) for f in maps))

    @cache
    def matrix(self, size, d):
        if any(len(f) != size or min(f, default=0) < 0 for f in self.maps):
            raise ValueError("kernel substitution does not match target")
        kernels = []
        for f in self.maps:
            first = {}
            basis = []
            for i, y in enumerate(f):
                if y and y not in first:
                    first[y] = i
                else:
                    column = sp.eye(size)[:, i]
                    if y:
                        column[first[y]] -= 1
                    basis.append(column)
            kernels.append(_columns(size, basis))

        def blocks():
            for slots in combinations(range(d), len(self.maps)):
                chosen = dict(zip(slots, kernels))
                factors = [chosen.get(j, sp.eye(size)) for j in range(d)]
                if not factors:
                    yield sp.eye(1)
                elif all(m.cols for m in factors):
                    yield sp.kronecker_product(*factors)

        return sp.Matrix.hstack(sp.zeros(size**d, 0), *blocks())


@dataclass(frozen=True)
class Sum:
    parts: tuple = ()

    def matrix(self, size, d):
        return sp.Matrix.hstack(sp.zeros(size**d, 0), *(p.matrix(size, d) for p in self.parts))


@dataclass(frozen=True)
class Intersection:
    parts: tuple

    def matrix(self, size, d):
        a = sp.eye(size**d)
        for part in self.parts:
            b = part.matrix(size, d)
            a = a * _kernel(a.row_join(-b))[:a.cols, :]
        return a


@dataclass
class Variable:
    """Each allowed pair (S,v) allows the vector v on every word using only S."""
    letters: int
    dimension: int = 1
    allowed: tuple | None = None

    def vectors(self, word):
        if self.allowed is None:
            yield from sp.eye(self.dimension).columnspace()
            return
        for s, v in self.allowed:
            if set(word) <= set(s):
                col = _integer(sp.Matrix(v))
                if col.shape != (self.dimension, 1):
                    raise ValueError("wrong generator size")
                yield col


@dataclass
class Equation:
    """Each term is (variable index, substitution, coefficient matrix)."""
    letters: int
    terms: tuple
    rhs: dict
    dimension: int = 1
    modulo: object = Sum()


@dataclass
class Obstruction:
    degree: int
    modulus: int
    row: tuple

    def verifies(self, variables, equations):
        """Check on every allowed column and on the prescribed values."""
        a, b, _ = system(variables, equations, self.degree)
        h = sp.Matrix([self.row])
        return (self.modulus > 1 and h.shape == (1, a.rows)
                and all(x % self.modulus == 0 for x in h * a)
                and (h * b)[0] % self.modulus != 0)



def system(variables, equations, d):
    """Build one finite integer system on basis words of length d."""
    columns = [(i, w, v) for i, var in enumerate(variables)
               for w in product(_letters(var.letters), repeat=d) for v in var.vectors(w)]
    matrices = []
    rhs = []
    slack = []
    for eq in equations:
        places = {t: i * eq.dimension
                  for i, t in enumerate(product(_letters(eq.letters), repeat=d))}
        m = len(places) * eq.dimension
        a, b = sp.zeros(m, len(columns)), sp.zeros(m, 1)
        for w, vec in eq.rhs.items():
            if any(abs(x) > eq.letters or x == 0 for x in w) or len(vec) != eq.dimension:
                raise ValueError("bad right side")
            for t, c in to_tensor({w: 1}, d).items():
                if len(t) == d:
                    start = places[t]
                    b[start:start + eq.dimension, :] += c * _integer(sp.Matrix(vec))
        for i, f, matrix in eq.terms:
            matrix = _integer(sp.Matrix(matrix))
            if (i < 0 or i >= len(variables) or len(f) != variables[i].letters
                    or any(y < 0 or y > eq.letters for y in f)
                    or matrix.shape != (eq.dimension, variables[i].dimension)):
                raise ValueError("term has wrong substitution or matrix shape")
            for j, (index, w, v) in enumerate(columns):
                if index != i:
                    continue
                t = tuple(f[x - 1] for x in w)
                if 0 not in t:
                    start = places[t]
                    a[start:start + eq.dimension, j] += matrix * v
        matrices.append(a)
        rhs.append(b)
        basis = eq.modulo.matrix(eq.letters, d)
        slack.append(sp.kronecker_product(basis, sp.eye(eq.dimension))
                     if basis.cols else sp.zeros(m, 0))
    left = sp.Matrix.vstack(*matrices)
    return left.row_join(sp.diag(*slack)), sp.Matrix.vstack(*rhs), columns



def solve(variables, equations):
    """Return one list of finite integer measures or a modular obstruction."""
    if not equations:
        return [{} for _ in variables]
    if any(v.letters <= 0 or v.dimension <= 0 for v in (*variables, *equations)):
        raise ValueError("use nonempty alphabets and positive coefficient dimensions")
    n = max((radius(w) for e in equations for w in e.rhs), default=0)
    answers = [{} for _ in variables]
    for d in range(2 * n + 1):
        a, b, slots = system(variables, equations, d)
        if not any(b):
            continue
        diagonal, left, right = _smith(a)
        target = left * b
        y = sp.zeros(a.cols, 1)
        for i, z in enumerate(target):
            div = int(diagonal[i, i]) if i < a.cols else 0
            if div and z % div == 0:
                y[i] = z // div
            elif z:
                modulus = abs(div) if div else abs(int(z)) + 1
                return Obstruction(d, modulus, tuple(int(c) % modulus for c in left[i, :]))
        solution = right * y
        assert a * solution == b
        for j, (i, w, v) in enumerate(slots):
            if not solution[j]:
                continue
            for g, c in from_tensor({w: int(solution[j])}).items():
                ans = answers[i]
                ans[g] = ans.get(g, sp.zeros(v.rows, 1)) + c * v
    return [{g: tuple(map(int, v)) for g, v in a.items() if any(v)} for a in answers]
