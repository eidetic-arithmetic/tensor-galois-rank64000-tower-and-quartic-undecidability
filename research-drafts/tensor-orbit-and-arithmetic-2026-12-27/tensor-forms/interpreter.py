"""Exact rational checks for the fixed tensor comparison interpreter."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt, lcm

import sympy as sp


@dataclass(frozen=True)
class Gaussian:
    real: Fraction = Fraction(0)
    imag: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "real", Fraction(self.real))
        object.__setattr__(self, "imag", Fraction(self.imag))

    def __mul__(self, other):
        a, b = self.real, self.imag
        c, d = other.real, other.imag
        return Gaussian(a * c - b * d, a * d + b * c)

    def __neg__(self):
        return Gaussian(-self.real, -self.imag)

    def conjugate(self):
        return Gaussian(self.real, -self.imag)

    def norm(self):
        return self.real**2 + self.imag**2

    def inverse(self):
        norm = self.norm()
        return Gaussian(self.real / norm, -self.imag / norm)

    def __pow__(self, n):
        if type(n) is not int:
            raise ValueError("use an integer power")
        if n < 0:
            return self.inverse() ** (-n)
        denominator = lcm(self.real.denominator, self.imag.denominator)
        a, b = int(self.real * denominator), int(self.imag * denominator)
        x, y = 1, 0
        remaining = n
        while remaining:
            if remaining % 2:
                x, y = x * a - y * b, x * b + y * a
            remaining //= 2
            if remaining:
                a, b = a * a - b * b, 2 * a * b
        scale = denominator**n
        return Gaussian(Fraction(x, scale), Fraction(y, scale))


PRIMES = (Gaussian(2, 1), Gaussian(3, 2), Gaussian(4, 1))
ROTATIONS = tuple(p * p.conjugate().inverse() for p in PRIMES)


def b(h, j):
    """The imaginary part of the j-th power of rotation h (h indexed 0..2)."""
    return (ROTATIONS[h] ** j).imag


def s(h, j):
    """The real part of the 2j-th power of rotation h."""
    return (ROTATIONS[h] ** (2 * j)).real


def values(j):
    if type(j) is not int or j < 1:
        raise ValueError("use a positive rotation index")
    x, y, z = (s(h, j) for h in range(3))
    return (*(b(h, j) for h in range(3)), x - y, x - z, x + y - z)


def signs(j):
    row = values(j)
    if not all(row):
        raise ArithmeticError("a sign cut unexpectedly vanished")
    return tuple(x > 0 for x in row)


def scalar(index):
    if type(index) is not int or index < 0:
        raise ValueError("use a nonnegative machine index")
    j, d = divmod(index, 6)
    return values(j + 1)[d]


def bit(index):
    """The exact comparison F_a ≃_Q F_1 for this sequence."""
    a = scalar(index)
    if not a:
        raise ArithmeticError("the geometric orbit excludes a=0")
    return a > 0


def scalar_prefix(length):
    if type(length) is not int or length < 0:
        raise ValueError("length must be nonnegative")
    output = []
    points = [Gaussian(1)] * 3
    for j in range((length + 5) // 6):
        points = [u * v for u, v in zip(points, ROTATIONS)]
        x, y, z = ((u * u).real for u in points)
        output.extend((*(u.imag for u in points), x - y, x - z, x + y - z))
    return tuple(output[:length])


def recurrence():
    """Low-to-high coefficients of the monic degree-72 annihilator."""
    poly = [Fraction(1)]
    for rotation in ROTATIONS:
        for e in (1, 2):
            real = (rotation**e).real
            updated = [Fraction(0)] * (len(poly) + 12)
            for j, coefficient in enumerate(poly):
                updated[j] += coefficient
                updated[j + 6] -= 2 * real * coefficient
                updated[j + 12] += coefficient
            poly = updated
    return tuple(poly)


@dataclass(frozen=True)
class InterpreterMachine:
    coefficients: tuple = recurrence()

    def initial(self):
        return (*scalar_prefix(len(self.coefficients) - 1), Fraction(1))

    def step(self, state):
        if len(state) != len(self.coefficients):
            raise ValueError("wrong companion state dimension")
        latest = -sum(c * x for c, x in zip(self.coefficients[:-1], state[:-1]))
        return (*state[1:-1], latest, state[-1])

    def output(self, state):
        if len(state) != len(self.coefficients):
            raise ValueError("wrong companion state dimension")
        return multiplication_tensor(state[0], state[-1])


def _block(z):
    return sp.Matrix([[z.real, -z.imag], [z.imag, z.real]])


J = sp.diag(_block(Gaussian(0, 1)), _block(Gaussian(0, 1)))


def multiplication_tensor(a, unit_coefficient=1):
    """Output-indexed 5x5 matrices, linear in the two supplied coefficients."""
    a = Fraction(a)
    unit_coefficient = sp.Rational(Fraction(unit_coefficient))
    scalar_slice = sp.diag(unit_coefficient, sp.Rational(a) * (sp.eye(4) - J))
    slices = [scalar_slice]
    for j in range(1, 5):
        matrix = sp.zeros(5)
        matrix[0, j] = matrix[j, 0] = unit_coefficient
        slices.append(matrix)
    return tuple(slices)


def four_squares(n):
    """Small exact four-square search, suitable for rational witness examples."""
    if type(n) is not int or n < 0:
        raise ValueError("the integer must be nonnegative")
    sums = {}
    for a in range(isqrt(n) + 1):
        for b in range(a, isqrt(n - a * a) + 1):
            value = a * a + b * b
            sums.setdefault(value, (a, b))
            if n - value in sums:
                return (*sums[value], *sums[n - value])
    raise AssertionError("Lagrange's four-square theorem requires a match")


def unitary_similitude(a, b=1):
    """A rational linear map commuting with J and scaling S by a/b > 0."""
    k = Fraction(a) / Fraction(b)
    if k <= 0:
        raise ValueError("a positive rational similarity factor is required")
    p, q, r, s0 = four_squares(k.numerator * k.denominator)
    d = k.denominator
    z = Gaussian(Fraction(p, d), Fraction(q, d))
    w = Gaussian(Fraction(r, d), Fraction(s0, d))
    return _block(z).row_join(_block(-w.conjugate())).col_join(
        _block(w).row_join(_block(z.conjugate())))


def comparison(a, b=1, c=1, d=1):
    h = sp.diag(1, unitary_similitude(a, b))
    return c * h, d * h, c * d * h


def verify_comparison(a, b, transformations):
    x, y, out = transformations
    if any(m.shape != (5, 5) or not sp.simplify(m.det()) for m in transformations):
        return False
    source = multiplication_tensor(a)
    target = multiplication_tensor(b)
    return all((x.T * target[k] * y - sum((out[k, j] * source[j] for j in range(5)), sp.zeros(5)))
               .applyfunc(sp.simplify) == sp.zeros(5) for k in range(5))


def split_similitude(a, b=1):
    """A similitude over Q(i), including every negative ratio."""
    ratio = sp.Rational(Fraction(a) / Fraction(b))
    if not ratio:
        raise ValueError("the comparison ratio must be nonzero")
    identity = sp.eye(4)
    positive = (identity - sp.I * J) / 2
    negative = (identity + sp.I * J) / 2
    return ratio * positive + negative


def rotation_order(h, i, j):
    """Sign of s_h(i)-s_h(j), computed by the two imaginary-part signs."""
    if i == j:
        return 0
    left, right = b(h, i + j), b(h, i - j)
    return (-1 if (left > 0) == (right > 0) else 1)


def cross_witness(triples, x, y, h, *, greater=True):
    """A finite witness for the cross-order cut, or None if none was sampled."""
    if h not in (1, 2):
        raise ValueError("the right reading is from rotation 1 or 2")
    for j, row in enumerate(triples, 1):
        if greater and x > row[0] > row[h] > y:
            return j
        if not greater and x < row[0] < row[h] < y:
            return j
    return None


def sum_witness(triples, x, y, z):
    """A witness for x+y>z using the sixth sign and one-sided bounds."""
    return next((j for j, (p, q, r) in enumerate(triples, 1)
                 if p < x and q < y and r > z and p + q > r), None)


def _cosine_product(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            for k in (i + j, abs(i - j)):
                c[k] = c.get(k, 0) + Fraction(x * y, 2)
    return {k: x for k, x in c.items() if x}


def cosine_reduction(monomials, indices):
    """Reduce a rational polynomial in sampled cosines to a signed sum.

    monomials maps nonnegative exponent tuples to rational coefficients.
    The output maps index sums/differences to rational coefficients,
    with the constant term read at index zero.
    """
    indices = tuple(indices)
    if any(type(i) is not int or i < 1 for i in indices):
        raise ValueError("the input samples need positive indices")
    result = {}
    for powers, coefficient in monomials.items():
        if len(powers) != len(indices) or any(type(n) is not int or n < 0 for n in powers):
            raise ValueError("polynomial monomials need nonnegative integer powers")
        term = {0: Fraction(coefficient)}
        for index, power in zip(indices, powers):
            for _ in range(power):
                term = _cosine_product(term, {index: Fraction(1)})
        for j, x in term.items():
            result[j] = result.get(j, 0) + x
    return {j: x for j, x in result.items() if x}


def sample_intervals(samples):
    """Exact centers, radii and lengths in the finite prefix, using 1-based indices."""
    samples = tuple(map(Fraction, samples))
    if len(set(samples)) != len(samples) or any(not -1 < x < 1 for x in samples):
        raise ValueError("samples must be distinct and lie in (-1,1)")
    radii = tuple(min((Fraction(1, 4), *(abs(x - y) for y in samples[:i]))) for i, x in enumerate(samples))
    return tuple((x, rho, rho**3) for x, rho in zip(samples, radii))


def tail_totals(samples):
    intervals = sample_intervals(samples)
    totals = []
    for i, (x, _, e) in enumerate(intervals):
        total = sum(f for y, _, f in intervals[i + 1:] if x <= y + f and y <= x + e)
        totals.append((total, 7 * e**3))
    return tuple(totals)


@dataclass(frozen=True)
class Chart:
    left: int
    right: int
    center_index: int
    delta_index: int


def chart_hits(samples, chart):
    size = len(samples)
    if not 1 <= chart.left <= chart.right <= size or not 1 <= chart.center_index <= size:
        raise ValueError("chart boundaries must refer to existing samples")
    intervals = sample_intervals(samples[:chart.right])
    center = Fraction(samples[chart.center_index - 1])
    return tuple((i, e / (center - x)) for i, (x, _, e) in enumerate(intervals, 1)
                 if chart.left <= i <= chart.right and 0 < center - x < e)


def accepted_chart(samples, chart):
    if not 1 <= chart.delta_index <= len(samples):
        raise ValueError("chart tolerance must refer to an existing sample")
    delta = Fraction(samples[chart.delta_index - 1])
    hits = chart_hits(samples, chart)
    if not hits or not 0 < delta < Fraction(1, 10):
        return False
    first, last = hits[0][1], hits[-1][1]
    return (1 < first < 1 + delta and 1000 * delta * last**2 < 1 and all(
        1 - delta < u - v < 1 + delta for (_, v), (_, u) in zip(hits, hits[1:])))


def same_rank(left, right):
    return abs(left - right) < Fraction(1, 4)


def chart_operation(x, y, z, operation):
    if operation == "add":
        return abs(x + y - z) < Fraction(1, 4)
    if operation == "multiply":
        return abs(x * y - z) < Fraction(1, 4)
    raise ValueError("use add or multiply")


def rank_labels(samples, chart, n, lambda_index):
    """Return the unique nearest-gap labels, or None for an ambiguous gap."""
    if not 1 <= n <= len(samples) or not 1 <= lambda_index <= len(samples):
        raise ValueError("label and scale indices must refer to samples")
    scale = Fraction(samples[lambda_index - 1])
    if scale <= 0:
        raise ValueError("label scale must be positive")
    predictions = tuple(scale * (2 + Fraction(x)) for x in samples[:n])
    labels = []
    previous = Fraction(0)
    for _, u in chart_hits(samples, chart):
        distances = tuple(abs(u - previous - 1 - p) for p in predictions)
        best = min(distances)
        if distances.count(best) != 1:
            return None
        labels.append(distances.index(best) + 1)
        previous = u
    return tuple(labels)


def _charted_distance(previous, lo, hi):
    """Choose a center at distance d to the left of c with u in (lo,hi)."""
    target = (lo + hi) / 2
    upper = previous**3 / target
    if 0 < upper < previous and lo < (previous - upper)**3 / upper < hi:
        return upper
    lower = (previous - upper)**3 / target
    if not 0 < lower < upper < previous:
        raise ValueError("the chart anchor must be sufficiently close to its center")
    while True:
        distance = (lower + upper) / 2
        observed = (previous - distance)**3 / distance
        if lo < observed < hi:
            return distance
        if observed >= hi:
            lower = distance
        else:
            upper = distance


def synthetic_chart(length, *, distractors=1, labels=False):
    """Construct a rational prefix realizing the chart inequalities.

    The prefix extends to a dense injective sequence by appending
    unlisted rational samples. The center itself is appended after R.
    """
    if type(length) is not int or length < 1 or type(distractors) is not int or distractors < 0:
        raise ValueError("use positive chart length and a nonnegative distractor count")
    delta = Fraction(1, 4000 * (length + 1)**2)
    scale = delta / (8 * length)
    prefix = [Fraction(1, 4) + Fraction(i, 8 * (length + 1)) for i in range(1, length + 1)] if labels else []
    targets, total = [], Fraction(0)
    if labels:
        for k, x in enumerate(prefix, 1):
            total += scale * (2 + x)
            targets.append(k + total)
        tolerance = scale / (64 * (length + 1))
    else:
        targets = [k + delta / 4 for k in range(1, length + 1)]
        tolerance = delta / 16
    prefix.append(delta)
    delta_index = len(prefix)
    prefix.append(scale)
    scale_index = len(prefix)
    previous = scale / 16
    prefix.append(-previous)
    left = len(prefix) + 1
    for k, target in enumerate(targets):
        previous = _charted_distance(previous, target - tolerance, target + tolerance)
        prefix.append(-previous)
        if k + 1 < length:
            for j in range(distractors):
                prefix.append(Fraction(1, 2) + Fraction(k * distractors + j + 1, 4 * length * distractors + 4))
    right = len(prefix)
    prefix.append(Fraction(0))
    return tuple(prefix), Chart(left, right, len(prefix), delta_index), scale_index


def torus_value(i, j):
    if type(i) is not int or type(j) is not int:
        raise ValueError("torus exponents must be integers")
    return Fraction(5)**i * Fraction(9)**j


def torus_cut(i, j, k, l):
    """The single four-index sign predicate on the split torus."""
    a = 1 + torus_value(i, j) - torus_value(k, l)
    if not a or a.numerator % 2 != 1 or a.denominator % 2 != 1:
        raise ArithmeticError("the parity argument failed")
    return a > 0


def torus_sample(j):
    """Return the unique integer i and rescaled sample in (-1,1)."""
    if type(j) is not int or j < 1:
        raise ValueError("sample index must be positive")
    i = 0
    value = torus_value(i, j)
    while value >= 5:
        value /= 5
        i -= 1
    if value <= 1:
        raise ArithmeticError("independence of powers of 5 and 9 failed")
    return i, (value - 3) / 2
