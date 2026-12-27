"""Integral tables and exact cancellations for a finite system of centers.

Input one representative of each center in increasing field degree.
embeddings[E,F] is a list of label maps, ONE PER EMBEDDING, with
multiplicities even if the maps agree. Coefficients are rational or int.
Label arithmetic uses powers.py. No field or Brauer oracle is implicit.
"""

from collections import Counter
from fractions import Fraction
from math import lcm

from sympy import Matrix, divisors

from powers import group, add, operator


def clean(x):
    return Counter({key: n for key, n in x.items() if n})


def combine(x, y, scale=1):
    z = Counter(x)
    for key, val in y.items():
        z[key] += scale * val
    return clean(z)


def no_labels(a):
    return ()


def identity(a):
    return a


def floor_readings(counts, cap):
    return [sum((d // t) * m for d, m in counts.items())
            for t in range(1, cap + 1)]


def unfloor(readings):
    out = {}
    for t in range(len(readings), 0, -1):
        n = readings[t - 1] - sum((d // t) * m for d, m in out.items())
        if n:
            out[t] = n
    return out


class Marks:
    def __init__(self, centers, moduli, embeddings, indices):
        self.centers = tuple(centers)
        self.moduli = moduli
        self.embeddings = embeddings
        self.indices = indices
        self.colors = {f: group(moduli[f]) for f in centers}
        self.orbits, self.rep = {}, {}
        for f in centers:
            action = embeddings[f, f]
            assert action
            reps = {}
            for c in self.colors[f]:
                orbit = tuple(sorted(set(a(c) for a in action)))
                assert c in orbit and len(action) % len(orbit) == 0
                assert indices[f, c] > 0
                self.rep[f, c] = orbit[0]
                reps[orbit[0]] = orbit
            self.orbits[f] = reps

    def mark(self, x, f):
        out = Counter()
        for (e, d, c), n in x.items():
            assert d > 0 and d % self.indices[e, c] == 0
            for a in self.embeddings.get((e, f), ()):
                out[d, a(c)] += n
        return clean(out)

    def table(self, x):
        return {f: self.mark(x, f) for f in self.centers}

    def decode(self, table, integral=True, positive=True):
        """Invert by subtracting all proper images; check stabilizer divisibility."""
        if set(table) != set(self.centers):
            raise ValueError("wrong field positions")
        x = Counter()
        for f in self.centers:
            row = combine(table[f], self.mark(x, f), -1)
            for (d, c), n in row.items():
                if (f, c) not in self.rep or d < 1 or d % self.indices[f, c]:
                    raise ValueError("index condition")
                if self.rep[f, c] != c:
                    continue
                size = len(self.embeddings[f, f]) // len(self.orbits[f][c])
                value = Fraction(n, size)
                if integral and value.denominator != 1:
                    raise ValueError("stabilizer divisibility")
                if positive and value < 0:
                    raise ValueError("negative multiplicity")
                x[f, d, c] = int(value) if integral else value
            if self.mark(x, f) != clean(table[f]):
                raise ValueError("failed field automorphism compatibility")
        return clean(x)

    def multiply(self, x, y):
        table = {}
        for f in self.centers:
            a, b = self.mark(x, f), self.mark(y, f)
            result = Counter()
            for (d, c), n in a.items():
                for (e, z), m in b.items():
                    result[d * e, add(c, z, self.moduli[f])] += n * m
            table[f] = clean(result)
        return self.decode(table, positive=False)

    def kernel(self, x, f, degree):
        """Basis of L_{f,degree}, using orbit sums in admissible colors."""
        colors = self.colors[f]
        orbits = [o for c, o in self.orbits[f].items()
                  if degree % self.indices[f, c] == 0]
        basis = Matrix([[int(c in o) for o in orbits] for c in colors])
        rows = self.mark(x, f)
        ops = [Matrix.zeros(0, len(colors))]
        for d in sorted({d for d, _ in rows}):
            row = {c: n for (a, c), n in rows.items() if a == d}
            ops.append(operator(row, self.moduli[f]))
        kernel = (Matrix.vstack(*ops) * basis).nullspace()
        return [clean({(degree, c): Fraction(int(q.p), int(q.q))
                        for c, q in zip(colors, basis * v)})
                for v in kernel]

    def failure(self, x):
        """Return least degree, position and actual positive witnesses or None."""
        candidates = []
        for f in self.centers:
            largest = lcm(*(self.indices[f, c] for c in self.colors[f]))
            if self.kernel(x, f, largest):
                candidates.extend((int(a), f) for a in divisors(largest))
        for degree, f in sorted(candidates, key=lambda item: item[0]):
            vectors = self.kernel(x, f, degree)
            if vectors:
                table = {e: Counter() for e in self.centers}
                table[f] = vectors[0]
                virtual = self.decode(table, integral=False, positive=False)
                den = lcm(*(q.denominator for q in virtual.values()))
                signed = Counter({a: int(n * den) for a, n in virtual.items()})
                assert not self.multiply(x, signed)
                return degree, f, +signed, -signed
        return None
