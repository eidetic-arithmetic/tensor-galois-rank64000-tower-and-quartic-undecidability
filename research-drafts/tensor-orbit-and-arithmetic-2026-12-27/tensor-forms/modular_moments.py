"""Universal nonvanishing of typed, unweighted vertex models over a prime field.

Labels are keys (source_type, target_type, kind), with distinct endpoint
types. Distinct labels and parallel occurrences are allowed. A test graph
uses only declared labels. Only graphs without isolated vertices are tested
by the decision procedure, although evaluate also accepts isolated vertices.

After powering and padding, universal nonvanishing is equality of every
homomorphism sum with the unit model. Order-p fixed points preserve those
sums. To see why a terminal model is detected, interpolate the indicators
of individual matrix entries by polynomials in their weights and allow
parallel edges for powers. Inclusion-exclusion on same-type identifications
then gives counts of injective weight-preserving maps as linear combinations
of test sums. A terminal model has a nonzero self-count modulo p, since it
has no order-p automorphism. Equality with the unit forces an injective
weight-preserving map into the unit. The state counts are still one modulo p,
so this map is a bijection.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import isqrt, prod


@dataclass(frozen=True)
class Graph:
    types: tuple
    edges: tuple = ()


@dataclass(frozen=True)
class Reduction:
    model: object
    sizes: tuple
    automorphisms: tuple

    @property
    def universal(self):
        return self.model.is_unit()


class Model:
    def __init__(self, p, sizes, matrices):
        if type(p) is not int or p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            raise ValueError("expected a prime modulus")
        self.p = p
        self.sizes = dict(sizes)
        if any(type(n) is not int or n < 0 for n in self.sizes.values()):
            raise ValueError("state counts must be nonnegative integers")
        self.matrices = {}
        for label, entries in matrices.items():
            source, target, _ = label
            if source == target or source not in self.sizes or target not in self.sizes:
                raise ValueError("a directed label must join two distinct declared types")
            rows = tuple(tuple(row) for row in entries)
            if len(rows) != self.sizes[source] or any(
                len(row) != self.sizes[target] for row in rows
            ):
                raise ValueError("matrix shape does not match its label")
            if any(type(x) is not int for row in rows for x in row):
                raise ValueError("weights must be exact prime-field residues")
            self.matrices[label] = tuple(tuple(x % p for x in row) for row in rows)

    def evaluate(self, graph):
        """Exact weighted homomorphism sum for this graph."""
        if any(t not in self.sizes for t in graph.types):
            raise ValueError("unknown graph type")
        labeled = []
        for i, j, kind in graph.edges:
            if not 0 <= i < len(graph.types) or not 0 <= j < len(graph.types):
                raise ValueError("invalid graph endpoint")
            label = graph.types[i], graph.types[j], kind
            if label not in self.matrices:
                raise ValueError("edge has an undeclared label")
            labeled.append((i, j, self.matrices[label]))
        return sum(
            prod(matrix[state[i]][state[j]] for i, j, matrix in labeled)
            for state in product(*(range(self.sizes[t]) for t in graph.types))
        ) % self.p

    def kronecker(self, exponent):
        """One state at each type is an exponent-tuple of old states."""
        if type(exponent) is not int or exponent < 1:
            raise ValueError("expected a positive Kronecker exponent")
        tuples = {t: tuple(product(range(n), repeat=exponent)) for t, n in self.sizes.items()}
        matrices = {
            (a, b, k): tuple(
                tuple(prod(matrix[i][j] for i, j in zip(x, y)) % self.p for y in tuples[b])
                for x in tuples[a]
            )
            for (a, b, k), matrix in self.matrices.items()
        }
        return Model(self.p, {t: len(states) for t, states in tuples.items()}, matrices)

    def pad(self):
        """Add all-zero dummy states until each type count is one modulo p."""
        sizes = {t: n + (1 - n) % self.p for t, n in self.sizes.items()}
        matrices = {
            (a, b, k): tuple(
                tuple(matrix[i][j] if i < self.sizes[a] and j < self.sizes[b] else 0
                      for j in range(sizes[b]))
                for i in range(sizes[a])
            )
            for (a, b, k), matrix in self.matrices.items()
        }
        return Model(self.p, sizes, matrices)

    def restrict(self, states):
        matrices = {
            (a, b, k): tuple(tuple(matrix[i][j] for j in states[b]) for i in states[a])
            for (a, b, k), matrix in self.matrices.items()
        }
        return Model(self.p, {t: len(states[t]) for t in self.sizes}, matrices)

    def is_unit(self):
        return all(n == 1 for n in self.sizes.values()) and all(
            matrix[0][0] == 1 for matrix in self.matrices.values()
        )

    def automorphism(self, maps):
        return (
            maps.keys() == self.sizes.keys()
            and all(sorted(maps[t]) == list(range(n)) for t, n in self.sizes.items())
            and all(matrix[i][j] == matrix[maps[a][i]][maps[b][j]]
                    for (a, b, _), matrix in self.matrices.items()
                    for i, row in enumerate(matrix) for j in range(len(row)))
        )

    def _incident(self):
        incident = {t: [] for t in self.sizes}
        for (a, b, k), matrix in self.matrices.items():
            incident[a].append((b, matrix))
            incident[b].append((a, tuple(
                tuple(matrix[i][j] for i in range(self.sizes[a]))
                for j in range(self.sizes[b])
            )))
        return incident

    def _color_blocks(self, incident):
        colors = {t: (0,) * n for t, n in self.sizes.items()}
        while True:
            new = {}
            for t, n in self.sizes.items():
                names = {}
                refined = []
                for i in range(n):
                    signature = (colors[t][i], tuple(
                        frozenset(Counter(zip(colors[u], rows[i])).items())
                        for u, rows in incident[t]
                    ))
                    refined.append(names.setdefault(signature, len(names)))
                new[t] = tuple(refined)
            if new == colors:
                break
            colors = new
        result = {}
        for t, row in colors.items():
            blocks = {}
            for i, color in enumerate(row):
                blocks.setdefault(color, []).append(i)
            result[t] = tuple(tuple(block) for block in blocks.values())
        return result

    def p_automorphism(self):
        """Return one automorphism of exact order p, or None.

        First use any p twins, then exhaust cyclic orbits in equitable color
        blocks. A partially defined orbit is checked against every already
        assigned adjacent state, in both directed orientations.
        """
        incident = self._incident()
        identity = {t: tuple(range(n)) for t, n in self.sizes.items()}
        for t, n in self.sizes.items():
            twins = {}
            for i in range(n):
                signature = tuple(rows[i] for _, rows in incident[t])
                block = twins.setdefault(signature, [])
                block.append(i)
                if len(block) == self.p:
                    cycle = dict(zip(block, block[1:] + block[:1]))
                    return identity | {t: tuple(cycle.get(x, x) for x in range(n))}

        blocks = tuple((t, block) for t, groups in self._color_blocks(incident).items()
                       for block in groups)
        assigned = {t: {} for t in self.sizes}
        for t, block in blocks:
            if len(block) < self.p:
                assigned[t].update((i, i) for i in block)

        def possible(t, x, y):
            return all(rows[x][i] == rows[y][j]
                       for u, rows in incident[t] for i, j in assigned[u].items())

        def search(moved):
            options = [(t, tuple(x for x in block if x not in assigned[t]))
                       for t, block in blocks if len(block) >= self.p]
            options = [(t, block) for t, block in options if block]
            if not options:
                if moved:
                    return {t: tuple(assigned[t][i] for i in range(n))
                            for t, n in self.sizes.items()}
                return None
            t, block = min(options, key=lambda entry: len(entry[1]))
            x, *others = block
            for tail in combinations(others, self.p - 1):
                for ordered in permutations(tail):
                    cycle = (x,) + ordered
                    arrows = tuple(zip(cycle, cycle[1:] + (x,)))
                    if all(possible(t, i, j) for i, j in arrows):
                        assigned[t].update(arrows)
                        found = search(True)
                        if found is not None:
                            return found
                        for i in cycle:
                            del assigned[t][i]
            if possible(t, x, x):
                assigned[t][x] = x
                found = search(moved)
                del assigned[t][x]
                return found
            return None

        return search(False)

    def decide(self):
        """Reduce the (p-1)-fold power and decide universal nonvanishing."""
        current = self.kronecker(self.p - 1).pad()
        steps = [dict(current.sizes)]
        actions = []
        while (automorphism := current.p_automorphism()) is not None:
            fixed = {
                t: tuple(i for i, j in enumerate(action) if i == j)
                for t, action in automorphism.items()
            }
            current = current.restrict(fixed)
            actions.append(automorphism)
            steps.append(dict(current.sizes))
        return Reduction(current, tuple(steps), tuple(actions))


def fiber_labels(p, sizes, fibers, exponents=None):
    """Create independent labels (tag, exponent) on tagged allowed pairs.

    fibers[(source,target,tag)] maps each allowed pair of state indices to
    its nonzero phase as a prime-field residue. An absent pair stays zero
    even at exponent zero. The default tests all exponents 0 through p-2.
    """
    powers = tuple(range(p - 1) if exponents is None else exponents)
    if any(type(n) is not int or n < 0 for n in powers):
        raise ValueError("exponents must be nonnegative integers")
    matrices = {}
    for (a, b, tag), allowed in fibers.items():
        if any(not (0 <= i < sizes[a] and 0 <= j < sizes[b])
               or type(phase) is not int or phase % p == 0
               for (i, j), phase in allowed.items()):
            raise ValueError("allowed pairs must have valid indices and nonzero phases")
        for exponent in powers:
            matrices[a, b, (tag, exponent)] = tuple(
                tuple(pow(allowed[i, j], exponent, p) if (i, j) in allowed else 0
                      for j in range(sizes[b]))
                for i in range(sizes[a])
            )
    return Model(p, sizes, matrices)
