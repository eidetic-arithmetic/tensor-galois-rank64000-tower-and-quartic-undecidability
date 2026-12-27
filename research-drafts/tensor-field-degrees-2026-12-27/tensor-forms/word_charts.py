"""Finite charts and compatible odd-word decisions for surjective letter diagrams.

Vertices and letters are indexed from zero. An arrow's image tuple gives
its target letter for each source letter. Binary charts store just the
subset of letters in the distinguished color, as an integer bit mask.
"""

from collections import defaultdict, deque
from dataclasses import dataclass
from functools import cache
from itertools import count, permutations, product

import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


@dataclass(frozen=True)
class Arrow:
    source: int
    target: int
    images: tuple


@dataclass(frozen=True)
class Diagram:
    sizes: tuple
    arrows: tuple = ()

    def __post_init__(self):
        if not self.sizes or any(type(n) is not int or n < 1 for n in self.sizes):
            raise ValueError("a diagram needs nonempty finite alphabets")
        for a in self.arrows:
            if (not 0 <= a.source < len(self.sizes) or not 0 <= a.target < len(self.sizes)
                    or len(a.images) != self.sizes[a.source] or set(a.images) != set(range(self.sizes[a.target]))):
                raise ValueError("every arrow must be a surjective letter map")


def _preimage(arrow, mask):
    return sum(1 << i for i, j in enumerate(arrow.images) if mask & (1 << j))


def _members(mask, size):
    return tuple(i for i in range(size) if mask & (1 << i))


@dataclass(frozen=True)
class SubsetChart:
    vertices: tuple
    arrows: tuple

    def fiber(self, diagram):
        alphabets = tuple(_members(mask, diagram.sizes[i]) for i, mask in self.vertices)
        positions = [{a: j for j, a in enumerate(letters)} for letters in alphabets]
        maps = tuple(Arrow(i, j, tuple(positions[j][diagram.arrows[e].images[a]] for a in alphabets[i]))
                     for i, j, e in self.arrows)
        return Diagram(tuple(map(len, alphabets)), maps)


def subset_charts(diagram):
    """Enumerate binary charts, each with its chosen color distinguished."""
    links = {(i, mask): [] for i, n in enumerate(diagram.sizes) for mask in range(1, (1 << n) - 1)}
    outgoing = defaultdict(list)
    for e, arrow in enumerate(diagram.arrows):
        for v in range(1, (1 << diagram.sizes[arrow.target]) - 1):
            source, target = (arrow.source, _preimage(arrow, v)), (arrow.target, v)
            links[source].append(target)
            links[target].append(source)
            outgoing[source].append((target, e))
    visited = set()
    for start in links:
        if start in visited:
            continue
        vertices = [start]
        visited.add(start)
        for u in vertices:
            for v in links[u]:
                if v not in visited:
                    visited.add(v)
                    vertices.append(v)
        positions = {v: i for i, v in enumerate(vertices)}
        arrows = tuple((i, positions[v], e) for i, u in enumerate(vertices) for v, e in outgoing[u])
        yield SubsetChart(tuple(vertices), arrows)


@cache
def _partitions(size, rank):
    """Unlabeled partitions in restricted-growth notation."""
    def extend(prefix, used):
        remaining = size - len(prefix)
        if remaining == 0:
            if used == rank:
                yield prefix
            return
        if rank - used <= remaining:
            for x in range(min(used + 1, rank)):
                yield from extend(prefix + (x,), max(used, x + 1))

    return tuple(extend((), 0))


def _normalize(blocks):
    names = tuple(dict.fromkeys(blocks))
    index = {a: i for i, a in enumerate(names)}
    return tuple(index[a] for a in blocks), names


def _inverse(p):
    return tuple(sorted(range(len(p)), key=p.__getitem__))


@dataclass(frozen=True)
class Monodromy:
    vertex: int
    partition: tuple
    permutation: tuple
    path: tuple

    def cycles(self):
        seen = set()
        for i, j in enumerate(self.permutation):
            if i in seen or i == j:
                continue
            cycle = []
            while i not in seen:
                seen.add(i)
                cycle.append(i)
                i = self.permutation[i]
            yield tuple(cycle)

    def subset(self, cycle):
        return sum(1 << x for x, color in enumerate(self.partition) if color in cycle)


def monodromies(diagram):
    """Find transport generators by exploring unlabeled, rather than labeled, partitions."""
    for rank in range(2, max(diagram.sizes) + 1):
        arcs = {(i, q): [] for i, n in enumerate(diagram.sizes) for q in _partitions(n, rank)}
        for e, arrow in enumerate(diagram.arrows):
            for target in _partitions(diagram.sizes[arrow.target], rank):
                source, transport = _normalize(tuple(target[j] for j in arrow.images))
                u, v = (arrow.source, source), (arrow.target, target)
                arcs[u].append((v, transport, e, True))
                arcs[v].append((u, _inverse(transport), e, False))
        visited = {}
        for start in arcs:
            if start in visited:
                continue
            vertices = [start]
            visited[start] = tuple(range(rank)), ()
            reported = set()
            for u in vertices:
                a, path = visited[u]
                for v, transport, e, forward in arcs[u]:
                    moved = tuple(transport[x] for x in a)
                    next_path = (*path, (e, forward))
                    if v not in visited:
                        visited[v] = moved, next_path
                        vertices.append(v)
                        continue
                    previous, earlier_path = visited[v]
                    reverse = _inverse(previous)
                    permutation = tuple(reverse[x] for x in moved)
                    if moved != previous and permutation not in reported:
                        reported.add(permutation)
                        loop = (*next_path, *((j, not rev) for j, rev in reversed(earlier_path)))
                        yield Monodromy(*start, permutation, loop)


def read_word(word, images):
    """Read a positive-first odd alternating word and freely reduce it."""
    reduced = []
    for i, a in enumerate(word):
        b = images[a]
        if reduced and reduced[-1] == b:
            reduced.pop()
        else:
            reduced.append(b)
    return tuple(reduced)


def verify_words(diagram, words):
    return (len(words) == len(diagram.sizes)
            and all(len(w) % 2 and all(0 <= a < size for a in w) for size, w in zip(diagram.sizes, words))
            and all(read_word(words[a.source], a.images) == read_word(words[a.target], tuple(range(diagram.sizes[a.target])))
                    for a in diagram.arrows))


def _solve_constraints(domains, constraints):
    """Finite binary equality CSP, with arc consistency before backtracking."""
    def consistent(candidates):
        changed = True
        while changed:
            changed = False
            for u, v, left, right in constraints:
                if u == v:
                    keep = tuple(x for x in candidates[u] if left(x) == right(x))
                    changed |= len(keep) < len(candidates[u])
                    candidates[u] = keep
                else:
                    common = {left(x) for x in candidates[u]} & {right(x) for x in candidates[v]}
                    keep_u = tuple(x for x in candidates[u] if left(x) in common)
                    keep_v = tuple(x for x in candidates[v] if right(x) in common)
                    changed |= len(keep_u) < len(candidates[u]) or len(keep_v) < len(candidates[v])
                    candidates[u], candidates[v] = keep_u, keep_v
                if not candidates[u] or not candidates[v]:
                    return False
        return True

    states = [list(domains)]
    while states:
        candidates = states.pop()
        if not consistent(candidates):
            continue
        variable = min((i for i, d in enumerate(candidates) if len(d) > 1),
                       key=lambda i: len(candidates[i]), default=None)
        if variable is None:
            return tuple(d[0] for d in candidates)
        for value in reversed(candidates[variable]):
            restricted = candidates.copy()
            restricted[variable] = (value,)
            states.append(restricted)
    return None


def _odd_words(size, maximum):
    level = [(a,) for a in range(size)]
    result = list(level)
    for _ in range(3, maximum + 1, 2):
        level = [(*w, a, b) for w in level for a in range(size) if a != w[-1] for b in range(size) if b != a]
        result.extend(level)
    return tuple(result)


def ordinary_at_length(diagram, maximum):
    """Find a compatible tuple of reduced odd words of length at most maximum."""
    if type(maximum) is not int or maximum < 1:
        raise ValueError("the maximum word length must be positive")
    domains = {n: _odd_words(n, maximum) for n in set(diagram.sizes)}
    constraints = [(a.source, a.target, lambda w, f=a.images: read_word(w, f), lambda w: w)
                   for a in diagram.arrows]
    return _solve_constraints([domains[n] for n in diagram.sizes], constraints)


def _ordinary_attempts(diagram):
    for length in count(3, 2):
        domains = {n: _odd_words(n, length) for n in set(diagram.sizes)}
        for words in product(*(domains[n] for n in diagram.sizes)):
            if max(map(len, words)) == length:
                yield words if verify_words(diagram, words) else None
        # The alphabets can all be singletons, so a level can be empty.
        yield None


@dataclass(frozen=True)
class CountObstruction:
    modulus: int
    coefficients: tuple


def _count_system(diagram):
    offsets = [0]
    for size in diagram.sizes:
        offsets.append(offsets[-1] + size)
    width = offsets[-1]
    rows = []
    for i, n in enumerate(diagram.sizes):
        rows.append({offsets[i] + j: 1 for j in range(n)})
    rhs = [1] * len(rows)
    for a in diagram.arrows:
        for b in range(diagram.sizes[a.target]):
            row = {offsets[a.source] + j: 1 for j, c in enumerate(a.images) if c == b}
            target = offsets[a.target] + b
            row[target] = row.get(target, 0) - 1
            rows.append({j: x for j, x in row.items() if x})
            rhs.append(0)
    return width, rows, rhs


def count_obstruction(diagram):
    """Return a finite signed-count obstruction, if one exists."""
    width, rows, rhs = _count_system(diagram)
    a = DomainMatrix(dict(enumerate(rows)), (len(rows), width), sp.ZZ)
    # Compress to a basis of the same integral column lattice before
    # asking for the Smith change of coordinates on the equations.
    basis = hermite_normal_form(a.to_Matrix())
    d, left, _ = (x.to_Matrix() for x in smith_normal_decomp(DomainMatrix.from_Matrix(basis).convert_to(sp.ZZ)))
    for i, b in enumerate(left * sp.Matrix(rhs)):
        pivot = int(d[i, i]) if i < basis.cols else 0
        b = int(b)
        if (pivot and b % pivot) or (not pivot and b):
            modulus = abs(pivot) if pivot else abs(b) + 1
            return CountObstruction(modulus, tuple(int(c) % modulus for c in left.row(i)))
    return None


def verify_count_obstruction(diagram, witness):
    width, rows, rhs = _count_system(diagram)
    q, coeffs = witness.modulus, witness.coefficients
    return (q > 1 and len(coeffs) == len(rows)
            and all(sum(c * row.get(j, 0) for c, row in zip(coeffs, rows)) % q == 0 for j in range(width))
            and sum(c * b for c, b in zip(coeffs, rhs)) % q != 0)


def _permutation_product(p, q):
    return tuple(p[j] for j in q)


@dataclass(frozen=True)
class FiniteObstruction:
    degree: int
    readings: tuple


def finite_solutions(diagram, degree, readings):
    """Solve the finite image of all comparisons for given permutation readings.

    readings[e][a] is the permutation assigned to letter a at arrow e's
    target. The result is one tuple of simultaneous vertex readings, or None.
    """
    identity = tuple(range(degree))
    if (type(degree) is not int or degree < 1 or len(readings) != len(diagram.arrows)
            or any(len(r) != diagram.sizes[a.target] or any(sorted(p) != list(identity) for p in r)
                   for a, r in zip(diagram.arrows, readings))):
        raise ValueError("provide permutations of one common degree at every arrow target")
    occurrences = [[] for _ in diagram.sizes]
    constraints = []
    for a, r in zip(diagram.arrows, readings):
        source_slot = len(occurrences[a.source])
        occurrences[a.source].append(tuple(r[b] for b in a.images))
        target_slot = len(occurrences[a.target])
        occurrences[a.target].append(r)
        constraints.append((a.source, a.target,
                            lambda x, j=source_slot: x[j], lambda x, j=target_slot: x[j]))
    domains = []
    for n, maps in zip(diagram.sizes, occurrences):
        base = tuple(m[0] for m in maps)
        inverses = tuple(_inverse(p) for p in base)
        moves = tuple(tuple(_permutation_product(m[a], inv) for m, inv in zip(maps, inverses))
                      for a in range(1, n))
        orbit = [base]
        seen = {base}

        def add(move, x):
            y = tuple(_permutation_product(g, v) for g, v in zip(move, x))
            if y not in seen:
                seen.add(y)
                orbit.append(y)

        generators = []
        for move in moves:
            old_size = len(orbit)
            add(move, base)
            if len(orbit) == old_size:
                continue
            generators.append(move)
            for i in range(1, old_size):
                add(move, orbit[i])
            i = old_size
            while i < len(orbit):
                for generator in generators:
                    add(generator, orbit[i])
                i += 1
        domains.append(tuple(orbit))
    return _solve_constraints(domains, constraints)


def finite_obstructions(diagram):
    """Enumerate finite tests fairly, yielding None at each successful test.

    Any finite family of quotient tests can use a common finite group by
    taking their direct product. That group embeds in a symmetric group
    via its regular action. At each arrow the target origin reads as 1.
    """
    degrees = tuple(diagram.sizes[a.target] - 1 for a in diagram.arrows)
    for degree in count(2):
        identity = tuple(range(degree))
        options = tuple(permutations(identity))
        for assignment in product(options, repeat=sum(degrees)):
            readings = []
            offset = 0
            for n in degrees:
                readings.append((identity, *assignment[offset:offset + n]))
                offset += n
            readings = tuple(readings)
            if finite_solutions(diagram, degree, readings) is None:
                yield FiniteObstruction(degree, readings)
            else:
                yield None


def verify_finite_obstruction(diagram, witness):
    return finite_solutions(diagram, witness.degree, witness.readings) is None


@dataclass(frozen=True)
class Decision:
    passes: bool | None
    words: tuple | None = None
    obstruction: CountObstruction | FiniteObstruction | None = None


def search_words(diagram, *, rounds=None):
    """Interleave ordinary and finite searches.

    With no round limit, terminate if there is an ordinary solution or
    no profinite solution. The caller must justify coverage of this
    dichotomy, or set a finite round limit.
    """
    if rounds is not None and (type(rounds) is not int or rounds < 0):
        raise ValueError("a round limit is a nonnegative integer")
    words = ordinary_at_length(diagram, 1)
    if words is not None:
        return Decision(True, words)
    obstruction = count_obstruction(diagram)
    if obstruction is not None:
        return Decision(False, obstruction=obstruction)
    if rounds == 0:
        return Decision(None)
    finite = finite_obstructions(diagram)
    ordinary = _ordinary_attempts(diagram)
    steps = count() if rounds is None else range(rounds)
    for _ in steps:
        obstruction = next(finite)
        if obstruction is not None:
            return Decision(False, obstruction=obstruction)
        words = next(ordinary)
        if words is not None:
            return Decision(True, words)
    return Decision(None)


@dataclass(frozen=True)
class Hypotheses:
    """An obstruction accompanies the last bad fiber, or the global diagram."""
    trivial_transport: bool
    sections: bool
    monodromy: Monodromy | None = None
    bad_charts: tuple = ()
    obstruction: CountObstruction | FiniteObstruction | None = None


@cache
def _check_sections(diagram, inherited_a):
    for chart in subset_charts(diagram):
        fiber = chart.fiber(diagram)
        # A witnessed word already settles this fiber. A descends by
        # extending nested charts whenever the original A holds.
        direct = search_words(fiber, rounds=0)
        if direct.passes is False:
            return (chart,), direct.obstruction
        if direct.passes is True:
            continue
        if inherited_a:
            nested, obstruction = _check_sections(fiber, True)
        else:
            hypotheses = check_hypotheses(fiber)
            nested, obstruction = hypotheses.bad_charts, hypotheses.obstruction
        if nested:
            # Extending the fiber readings by an extra complement color
            # embeds the obstruction into a chart of the parent diagram.
            return (chart, *nested), obstruction
        if not inherited_a and not hypotheses.trivial_transport:
            # B on the child rules out a proper cycle; the remaining
            # monodromy already obstructs the child's profinite words.
            return (chart,), obstruction
        verdict = search_words(fiber)
        if verdict.passes is False:
            return (chart,), verdict.obstruction
    return (), None


@cache
def check_hypotheses(diagram):
    """Decide both A and B, with a bad-chart trace when available."""
    transport = None
    for loop in monodromies(diagram):
        transport = transport or loop
        for cycle in loop.cycles():
            if len(cycle) < len(loop.permutation):
                distinguished = loop.vertex, loop.subset(cycle)
                chart = next(c for c in subset_charts(diagram) if distinguished in c.vertices)
                obstruction = count_obstruction(chart.fiber(diagram))
                if obstruction is None:
                    raise AssertionError("proper cycle did not obstruct the distinguished fiber")
                return Hypotheses(False, False, loop, (chart,), obstruction)
    bad, obstruction = _check_sections(diagram, transport is None)
    if transport and not bad:
        # An all-color cycle may leave B intact but obstructs a global word.
        obstruction = count_obstruction(diagram)
    return Hypotheses(transport is None, not bad, transport, bad, obstruction)


def decide_words(diagram, *, extra_rounds=0):
    """Decide on the theorem's domain, and report exact outcomes found outside it."""
    direct = search_words(diagram, rounds=extra_rounds)
    if direct.passes is not None:
        return direct
    hypotheses = check_hypotheses(diagram)
    if hypotheses.trivial_transport and hypotheses.sections:
        return search_words(diagram)
    return Decision(None)
