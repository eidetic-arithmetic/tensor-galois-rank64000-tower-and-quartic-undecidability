"""Finite D-sets for periodic comparison classes.

D = (Z/q)^(r+1), H_n = <(1,n)>. Ordinary orbit multiplicities are
stored using graph subgroups enlarged by one common vertical subgroup.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product
from math import gcd, isqrt, lcm


def _parameters(q, r):
    if type(q) is not int or type(r) is not int or q < 2 or r < 1:
        raise ValueError("q >= 2 and r >= 1 are required")


def slopes(q, r):
    _parameters(q, r)
    return product(range(q), repeat=r)


def divisors(n):
    small = tuple(i for i in range(1, isqrt(n) + 1) if n % i == 0)
    return (*small, *(n // i for i in reversed(small) if i * i != n))


def mobius(n):
    result = 1
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            n //= p
            if n % p == 0:
                return 0
            result = -result
    return -result if n > 1 else result


def _add(q, a, b, scale=1):
    return tuple((x + scale * y) % q for x, y in zip(a, b))


def _slope(q, r, n):
    n = tuple(n)
    if len(n) != r or any(type(a) is not int for a in n):
        raise ValueError("the slope needs r integer coordinates")
    return tuple(x % q for x in n)


def _order(d, q):
    if type(d) is not int or d < 1 or q % d:
        raise ValueError("the subgroup order must divide q")


def rational_indicator(q, r, n):
    """The rational Burnside idempotent with mark 1 at H_n alone.

    Keys are (subgroup order, residue slope modulo that order).
    """
    _parameters(q, r)
    n = _slope(q, r, n)
    return {(d, tuple(x % d for x in n)): Fraction(d * mobius(q // d), q**(r + 1))
            for d in divisors(q) if mobius(q // d)}


def cyclic_virtual_mark(q, r, coefficients, n, order):
    """A subgroup mark of a virtual sum indexed as in rational_indicator."""
    _order(order, q)
    n = _slope(q, r, n)
    return sum(mult * (q**(r + 1) // d) for (d, m), mult in coefficients.items()
               if d % order == 0 and all((a - b) % order == 0 for a, b in zip(n, m)))


def cycle_counts(q, marks):
    """Invert the marks F_d of the unique subgroups of a cyclic group."""
    result = {}
    for length in divisors(q):
        count = sum(mobius(length // e) * marks[q // e] for e in divisors(length))
        if count < 0 or count % length:
            raise ValueError("these marks do not describe an ordinary cyclic set")
        if count:
            result[length] = count // length
    return result


def restrict_cycles(cycles, index):
    """Cycle counts after replacing a generator by its index-th power."""
    if type(index) is not int or index < 1:
        raise ValueError("use a positive subgroup index")
    restricted = Counter()
    for length, count in cycles.items():
        factor = gcd(length, index)
        restricted[length // factor] += factor * count
    return dict(sorted(restricted.items()))


def cycle_partition_bound(q, classes):
    """Cardinality bound using only the common proper cyclic restrictions."""
    if type(q) is not int or q < 2 or type(classes) is not int or classes < 1:
        raise ValueError("q >= 2 and a positive number of classes are required")
    squarefree = tuple(d for d in divisors(q) if mobius(d))
    return (classes - 1) * max(squarefree) * (len(squarefree) // 2)


@dataclass(frozen=True)
class Orbit:
    order: int
    slope: tuple
    multiplicity: int


@dataclass(frozen=True)
class PeriodicSet:
    q: int
    r: int
    vertical: frozenset
    representatives: dict
    orbits: tuple
    codes: dict
    scale: int
    top_shift: int
    fixed_points: int = 0

    @property
    def effective_order(self):
        return self.q**(self.r + 1) // len(self.vertical)

    @property
    def size(self):
        return self.fixed_points + sum(orbit.multiplicity * (self.effective_order // orbit.order) for orbit in self.orbits)

    def mark(self, n, order):
        _order(order, self.q)
        n = _slope(self.q, self.r, n)
        return self.fixed_points + sum(orbit.multiplicity * (self.effective_order // orbit.order) for orbit in self.orbits
                   if orbit.order % order == 0 and tuple(
                       (self.q // order) * (x - y) % self.q for x, y in zip(n, orbit.slope)) in self.vertical)

    def cycle_type(self, n, order=None):
        full = cycle_counts(self.q, {d: self.mark(n, d) for d in divisors(self.q)})
        order = self.q if order is None else order
        _order(order, self.q)
        return restrict_cycles(full, self.q // order)

    def orbit_stabilizer(self, orbit):
        """Materialize the stabilizer U + H_(slope, order)."""
        step = self.q // orbit.order
        return frozenset((a, *_add(self.q, v, orbit.slope, a))
                         for a, v in product(range(0, self.q, step), self.vertical))

    def permutation(self, element):
        """Materialize the action of one element, for small witnesses."""
        a, *b = _slope(self.q, self.r + 1, element)
        representatives = tuple(dict.fromkeys(self.representatives.values()))
        result = []
        for orbit in self.orbits:
            step = self.q // orbit.order
            states = tuple(product(range(step), representatives))
            index = {key: j for j, key in enumerate(states)}
            mapping = []
            for first, second in states:
                new_first = (first + a) % self.q
                reduced = new_first % step
                changed = _add(self.q, _add(self.q, second, b), orbit.slope, reduced - new_first)
                mapping.append(index[reduced, self.representatives[changed]])
            for _ in range(orbit.multiplicity):
                offset = len(result)
                result.extend(offset + j for j in mapping)
        result.extend(range(len(result), len(result) + self.fixed_points))
        return tuple(result)


def _vertical(q, r, colors, compress):
    zero = (0,) * r
    if not compress:
        return frozenset({zero})
    classes = {}
    for n, color in colors.items():
        classes.setdefault(color, []).append(n)
    least = min(classes.values(), key=len)
    if len(classes) == 1:
        return frozenset(colors)
    base = least[0]
    candidates = (_add(q, a, base, -1) for a in least)
    return frozenset(t for t in candidates if all(colors[_add(q, n, t)] == c for n, c in colors.items()))


def _quotient(q, keys, vertical):
    representatives = {}
    for n in keys:
        if n not in representatives:
            representatives.update({_add(q, n, t): n for t in vertical})
    return representatives


def _counts(q, r, colors, codes, vertical, representatives, scale, nonempty):
    effective_order = q**(r + 1) // len(vertical)
    quotient = tuple(dict.fromkeys(representatives.values()))
    rows = []
    top_shift = 0
    for d in divisors(q):
        sign = mobius(q // d)
        if not sign:
            continue
        step = q // d
        buckets = Counter()
        rep = {}
        for n in quotient:
            key = representatives[tuple(step * x % q for x in n)]
            buckets[key] += sign * codes[colors[n]]
            rep.setdefault(key, n)
        low = min(buckets.values())
        if d == q:
            top_shift = -low
        for key, count in buckets.items():
            difference = count - low
            if difference:
                rows.append((d, rep[key], difference))
    needed = lcm(*(effective_order // gcd(effective_order, d * value) for d, _, value in rows))
    if scale is None:
        scale = needed
    if type(scale) is not int or scale < 1 or scale % needed:
        raise ValueError(f"the scale must be a positive multiple of {needed}")
    orbits = tuple(Orbit(d, n, scale * d * value // effective_order) for d, n, value in rows)
    fixed_points = int(nonempty and not orbits)
    return PeriodicSet(q, r, vertical, representatives, orbits, dict(codes), scale,
                       scale * top_shift + fixed_points, fixed_points)


def construct(q, r, colors, *, compress=True, codes=None, scale=None, optimize=False, nonempty=True):
    """Construct one ordinary D-set realizing the supplied partition.

    The default codes are 0,...,k-1 with the largest class first.
    optimize=True tries all permutations of those codes. For fixed codes
    and the selected vertical quotient, the scale is the least positive
    integer scale, and the orbit counts are minimal among these graph
    stabilizers. No arbitrary subgroup enumeration is involved.
    """
    domain = tuple(slopes(q, r))
    colors = dict(colors)
    if colors.keys() != set(domain):
        raise ValueError("prescribe one color on every slope")
    colors = {n: colors[n] for n in domain}
    classes = Counter(colors.values())
    order = tuple(sorted(classes, key=lambda c: -classes[c]))
    if codes is None:
        codes = dict(zip(order, range(len(order))))
    elif optimize:
        raise ValueError("explicit codes and code-order optimization are alternatives")
    else:
        codes = dict(codes)
    if codes.keys() != classes.keys() or any(type(a) is not int for a in codes.values()) or len(set(codes.values())) != len(codes):
        raise ValueError("colors need distinct integer codes")
    vertical = _vertical(q, r, colors, compress)
    representatives = _quotient(q, domain, vertical)
    if optimize:
        def trials():
            for values in permutations(range(len(order))):
                data = _counts(q, r, colors, dict(zip(order, values)), vertical, representatives, None, nonempty)
                if scale is None:
                    yield data
                elif type(scale) is int and scale > 0 and scale % data.scale == 0:
                    yield _counts(q, r, colors, data.codes, vertical, representatives, scale, nonempty)

        best = min(trials(), key=lambda data: data.size, default=None)
        if best is None:
            raise ValueError("no code ordering is compatible with the specified scale")
        return best
    return _counts(q, r, colors, codes, vertical, representatives, scale, nonempty)


@dataclass(frozen=True)
class ExplicitDSet:
    q: int
    r: int
    stabilizers: tuple

    @property
    def size(self):
        return sum(self.q**(self.r + 1) // len(k) * count for k, count in self.stabilizers)

    def mark(self, n, order):
        _order(order, self.q)
        n = _slope(self.q, self.r, n)
        step = self.q // order
        generator = step % self.q, *(step * x % self.q for x in n)
        return sum(self.q**(self.r + 1) // len(k) * count for k, count in self.stabilizers if generator in k)

    def cycle_type(self, n, order=None):
        full = cycle_counts(self.q, {d: self.mark(n, d) for d in divisors(self.q)})
        order = self.q if order is None else order
        _order(order, self.q)
        return restrict_cycles(full, self.q // order)


def _subgroups(q, r):
    trivial = frozenset({(0,) * (r + 1)})
    seen = {trivial}
    queue = [trivial]
    elements = set(product(range(q), repeat=r + 1))
    for k in queue:
        for v in sorted(elements - k):
            new = set(k)
            coset = k
            while True:
                coset = {_add(q, u, v) for u in coset}
                if coset <= new:
                    break
                new.update(coset)
            g = frozenset(new)
            if g not in seen:
                seen.add(g)
                queue.append(g)
    return tuple(sorted(seen, key=lambda k: (len(k), tuple(sorted(k)))))


def minimize_tiny(q, r, colors, *, ceiling=None):
    """Exhaustively minimize size allowing every stabilizer, for tiny D.

    The search enumerates all subgroups of D and signed vectors of mark
    differences by increasing geometric size. If a supplied ceiling
    excludes every witness, return None.
    """
    domain = tuple(slopes(q, r))
    colors = dict(colors)
    if colors.keys() != set(domain):
        raise ValueError("prescribe one color on every slope")
    if ceiling is None:
        ceiling = construct(q, r, colors, optimize=False).size
    if type(ceiling) is not int or ceiling < 1:
        raise ValueError("the search ceiling must be positive")
    group_order = q**(r + 1)
    first = domain[0]
    if len(set(colors.values())) == 1:
        return ExplicitDSet(q, r, ((frozenset(product(range(q), repeat=r + 1)), 1),))

    def generator(n, d):
        return (q // d % q, *(q // d * x % q for x in n))

    proper = tuple((generator(n, d), generator(first, d))
                   for d in divisors(q) if 1 < d < q for n in product(range(d), repeat=r) if n != first)
    tops = tuple((generator(n, q), generator(first, q)) for n in domain[1:])
    comparisons = proper + tops
    weights = {}
    for k in _subgroups(q, r):
        size = group_order // len(k)
        if size > ceiling:
            continue
        signature = tuple(size * (int(a in k) - int(b in k)) for a, b in comparisons)
        previous = weights.get(signature)
        if any(signature) and (previous is None or size < previous[0]):
            weights[signature] = size, k

    def matches(signature):
        if any(signature[:len(proper)]):
            return False
        codes, assigned = {}, set()
        for n, value in zip(domain, (0, *signature[len(proper):])):
            c = colors[n]
            if c in codes:
                if codes[c] != value:
                    return False
            else:
                if value in assigned:
                    return False
                codes[c] = value
                assigned.add(value)
        return True

    initial = (0,) * len(comparisons)
    levels = [{} for _ in range(ceiling + 1)]
    levels[0][initial] = None
    for size, states in enumerate(levels):
        for signature in states:
            if size and matches(signature):
                result = Counter()
                total, address = size, signature
                while total:
                    old_size, old_sig, k = levels[total][address]
                    result[k] += 1
                    total, address = old_size, old_sig
                return ExplicitDSet(q, r, tuple(result.items()))
            for offset, (extra, k) in weights.items():
                if size + extra <= ceiling:
                    target = tuple(a + b for a, b in zip(signature, offset))
                    levels[size + extra].setdefault(target, (size, signature, k))
    return None


@dataclass(frozen=True)
class InflatedSet:
    source: PeriodicSet
    q: int

    @property
    def r(self):
        return self.source.r

    @property
    def size(self):
        return self.source.size

    def mark(self, n, order):
        _order(order, self.q)
        source_order = self.source.q // gcd(self.source.q, self.q // order)
        return self.source.mark(n, source_order)

    def cycle_type(self, n, order=None):
        order = self.q if order is None else order
        _order(order, self.q)
        source_order = self.source.q // gcd(self.source.q, self.q // order)
        return self.source.cycle_type(n, source_order)

    def permutation(self, element):
        return self.source.permutation(element)


def inflate(source, q):
    """Inflate along reduction of the modulus.

    For a nonconstant partition, the proper-subgroup condition survives
    precisely when the new modulus has the same prime divisors.
    """
    if type(q) is not int or q < 2 or q % source.q:
        raise ValueError("inflation requires a multiple of the source modulus")
    return InflatedSet(source, q)


def least_modulus(q, r, colors):
    """Smallest divisor with the same prime support through which colors factor."""
    domain = tuple(slopes(q, r))
    if colors.keys() != set(domain):
        raise ValueError("prescribe one color on every slope")
    radical = max(d for d in divisors(q) if mobius(d))
    for d in divisors(q):
        if d % radical:
            continue
        reduced = {}
        for n in domain:
            key = tuple(x % d for x in n)
            if key in reduced and reduced[key] != colors[n]:
                break
            reduced[key] = colors[n]
        else:
            return d, reduced
    raise AssertionError("the original modulus must work")
