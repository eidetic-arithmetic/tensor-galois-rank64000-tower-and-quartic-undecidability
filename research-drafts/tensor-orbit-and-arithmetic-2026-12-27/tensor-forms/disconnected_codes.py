"""Exact Burnside construction for graph restrictions in I^r semidirect G.

Groups are given by finite multiplication tables with identity numbered zero.
The construction uses only conjugacy classes of graph subgroups. The checker
also computes all subgroups of the small ambient groups and decomposes the
actual restricted actions on cosets.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property, lru_cache
from itertools import permutations, product
from math import gcd, lcm


class Group:
    def __init__(self, table):
        self.table = tuple(map(tuple, table))
        self.elements = range(len(self.table))
        self.full = frozenset(self.elements)
        self.inverses = tuple(row.index(0) for row in self.table)

    def __len__(self):
        return len(self.table)

    def times(self, x, y):
        return self.table[x][y]

    def conjugate(self, subgroup, x):
        inverse = self.inverses[x]
        return frozenset(self.table[self.table[x][h]][inverse] for h in subgroup)

    @lru_cache(maxsize=None)
    def representative(self, subgroup):
        orbit = {self.conjugate(subgroup, x) for x in self.elements}
        return min(orbit, key=lambda h: tuple(sorted(h)))

    @lru_cache(maxsize=None)
    def cosets(self, subgroup):
        """Representatives and point indices for the left cosets xH."""
        representatives = []
        indices = [-1] * len(self)
        for x in self.elements:
            if indices[x] < 0:
                index = len(representatives)
                representatives.append(x)
                for h in subgroup:
                    indices[self.table[x][h]] = index
        return tuple(representatives), tuple(indices)

    @lru_cache(maxsize=None)
    def mark(self, subgroup, stabilizer):
        representatives, indices = self.cosets(stabilizer)
        return sum(all(indices[self.table[h][x]] == j for h in subgroup)
                   for j, x in enumerate(representatives))

    @cached_property
    def subgroups(self):
        identity = frozenset({0})
        found = {identity}
        queue = [identity]
        for subgroup in queue:
            if len(subgroup) == len(self):
                continue
            for x in self.elements:
                if x in subgroup:
                    continue
                generators = tuple(subgroup) + (x,)
                current = list(subgroup)
                seen = set(subgroup)
                for y in current:
                    for g in generators:
                        z = self.table[y][g]
                        if z not in seen:
                            seen.add(z)
                            current.append(z)
                generated = frozenset(seen)
                if generated not in found:
                    found.add(generated)
                    queue.append(generated)
        return tuple(sorted(found, key=lambda h: (len(h), tuple(sorted(h)))))


def cyclic(order):
    return Group(tuple(tuple((a + b) % order for b in range(order))
                       for a in range(order)))


def symmetric_three():
    elements = tuple(permutations(range(3)))
    index = {g: i for i, g in enumerate(elements)}
    return Group(tuple(tuple(index[tuple(g[h[a]] for a in range(3))]
                             for h in elements) for g in elements))


@dataclass(frozen=True)
class CodeSets:
    scale: int
    virtual: dict
    padding: dict
    ordinary: dict


class DisconnectedCodes:
    def __init__(self, base, q, r):
        if not isinstance(q, int) or not isinstance(r, int) or q < 2 or r < 1:
            raise ValueError("expected q >= 2 and r >= 1")
        self.base = base
        self.q = q
        self.r = r
        rank = len(base) - 1
        self.rank = rank
        self.slopes = tuple(product(range(q), repeat=r))
        self.vectors = tuple(product(range(q), repeat=r * rank))
        self.vector_index = {v: j for j, v in enumerate(self.vectors)}
        self.cocycle = tuple(tuple(int(a == g) for a in range(1, len(base)))
                             for g in base.elements)
        self.acted = tuple(tuple(self.act(g, v) for v in self.vectors)
                           for g in base.elements)
        self.ambient = Group(tuple(
            tuple(self.encode(self.add(u, self.acted[g][j]), base.times(g, h))
                  for j, h in product(range(len(self.vectors)), base.elements))
            for u, g in product(self.vectors, base.elements)
        ))
        # A subgroup of a graph is its restriction to a subgroup of G.
        # Containment of graph orbits therefore supplies a closed triangular
        # subsystem of the full table of marks.
        self.graph_reps = {
            (h, n): self.ambient.representative(self.graph(h, n))
            for h, n in product(base.subgroups, self.slopes)
        }
        self.classes = tuple(sorted(set(self.graph_reps.values()),
                                    key=lambda h: (-len(h), tuple(sorted(h)))))

    def encode(self, vector, g):
        return self.vector_index[vector] * len(self.base) + g

    def decode(self, index):
        v, g = divmod(index, len(self.base))
        return self.vectors[v], g

    def act(self, g, vector):
        """Left-regular action; the omitted coefficient at 1 is -sum."""
        answer = []
        inverse = self.base.inverses[g]
        for j in range(self.r):
            start = j * self.rank
            u = vector[start:start + self.rank]
            full = ((-sum(u)) % self.q,) + u
            answer.extend(full[self.base.times(inverse, h)]
                          for h in range(1, len(self.base)))
        return tuple(answer)

    def add(self, u, v, scale=1):
        return tuple((a + scale * b) % self.q for a, b in zip(u, v))

    def graph_lift(self, n, g):
        vector = tuple(a * x % self.q for a in n for x in self.cocycle[g])
        return self.encode(vector, g)

    def graph(self, subgroup, n):
        return frozenset(self.graph_lift(n, h) for h in subgroup)

    def graph_twist(self, subgroup, slope):
        image = []
        for x in subgroup:
            v, g = self.decode(x)
            shift, _ = self.decode(self.graph_lift(slope, g))
            image.append(self.encode(self.add(v, shift), g))
        return self.ambient.representative(frozenset(image))

    def descends(self, codes, divisor):
        return all(
            len({row[n] for n in self.slopes if all((x - y) % divisor == 0
                                                   for x, y in zip(n, m))}) == 1
            for row in codes.values()
            for m in product(range(divisor), repeat=self.r)
        )

    def prescribe(self, codes):
        for row in codes.values():
            if set(row) != set(self.slopes):
                raise ValueError("each label needs a code at every slope")
        decisions = {d: self.descends(codes, d)
                     for d in {gcd(self.q, len(h)) for h in self.base.subgroups}}
        output = {label: {} for label in codes}
        for (h, n), subgroup in self.graph_reps.items():
            active = decisions[gcd(self.q, len(h))]
            for label, row in codes.items():
                value = row[n] if active else 0
                if output[label].setdefault(subgroup, value) != value:
                    raise ValueError("marks disagree on conjugate graph subgroups")
        return output

    def compile_marks(self, prescribed):
        """Invert graph marks, clear denominators and pad by a twist-stable set."""
        graph_classes = set(self.classes)
        if any(not set(row) <= graph_classes for row in prescribed.values()):
            raise ValueError("mark assignments must use graph conjugacy representatives")
        rational = {}
        for label, row in prescribed.items():
            orbit_counts = {}
            for h in self.classes:
                target = row.get(h, 0)
                remainder = target - self.mark(orbit_counts, h)
                if remainder:
                    orbit_counts[h] = Fraction(remainder, self.ambient.mark(h, h))
            rational[label] = orbit_counts
        scale = lcm(*(x.denominator for row in rational.values() for x in row.values()))
        virtual = {label: {h: int(x * scale) for h, x in row.items()}
                   for label, row in rational.items()}
        # The twists carry the zero-slope graph to every other graph over
        # the same H. Equalize multiplicities over each twist orbit.
        padding = {}
        for h in self.classes:
            if h in padding:
                continue
            orbit = {self.graph_twist(h, n) for n in self.slopes}
            needed = max((0, *(-row.get(k, 0) for row in virtual.values() for k in orbit)))
            padding.update({k: needed for k in orbit})
        padding = {h: x for h, x in padding.items() if x}
        ordinary = {}
        for label, row in virtual.items():
            coefficients = {h: row.get(h, 0) + padding.get(h, 0) for h in self.classes}
            ordinary[label] = {h: x for h, x in coefficients.items() if x}
        return CodeSets(scale, virtual, padding, ordinary)

    def build(self, codes):
        return self.compile_marks(self.prescribe(codes))

    def mark(self, orbits, subgroup):
        return sum(x * self.ambient.mark(subgroup, h) for h, x in orbits.items())

    def restriction(self, orbits, subgroup, slope):
        """Decompose the actual coset actions as H-orbits by stabilizer."""
        answer = Counter()
        lifts = {h: self.graph_lift(slope, h) for h in subgroup}
        for stabilizer, count in orbits.items():
            representatives, indices = self.ambient.cosets(stabilizer)
            unseen = set(range(len(representatives)))
            while unseen:
                j = min(unseen)
                x = representatives[j]
                images = {h: indices[self.ambient.times(g, x)] for h, g in lifts.items()}
                unseen.difference_update(images.values())
                fixed = frozenset(h for h, y in images.items() if y == j)
                key = min((self.base.conjugate(fixed, h) for h in subgroup),
                          key=lambda k: tuple(sorted(k)))
                answer[key] += count
        return {h: x for h, x in answer.items() if x}


def table_for(slopes, **labels):
    return {label: dict(zip(slopes, values, strict=True)) for label, values in labels.items()}


def check_graphs(system):
    base = system.base
    zero = (0,) * (system.r * system.rank)
    ambient = system.ambient
    for g, h, n in product(base.elements, base.elements, system.slopes):
        assert ambient.times(system.graph_lift(n, g), system.graph_lift(n, h)) == (
            system.graph_lift(n, base.times(g, h))
        )

    multiples = {}
    for subgroup in base.subgroups:
        trivial = system.graph(subgroup, (0,) * system.r)
        graphs = {ambient.conjugate(trivial, system.encode(u, 0)) for u in system.vectors}
        for m in range(system.q):
            slope = (m,) + (0,) * (system.r - 1)
            # Use the actual coboundary equation for every u, independently
            # of the conjugacy computation used by the mark solver.
            found = any(
                all(
                    system.add(u, system.act(h, u), -1) ==
                    system.decode(system.graph_lift(slope, h))[0]
                    for h in subgroup
                )
                for u in system.vectors
            )
            assert found == (m % gcd(system.q, len(subgroup)) == 0)
            graph = system.graph(subgroup, slope)
            assert (graph in graphs) == found
        multiples[subgroup] = gcd(system.q, len(subgroup))
        assert system.encode(zero, 0) == 0
    for (h, n), (k, m) in product(system.graph_reps, repeat=2):
        d = multiples[h]
        same_base = base.representative(h) == base.representative(k)
        same_residue = all((a - b) % d == 0 for a, b in zip(n, m))
        assert (system.graph_reps[h, n] == system.graph_reps[k, m]) == (same_base and same_residue)


def check_example(name, system, codes, *, all_ambient=False):
    check_graphs(system)
    sets = system.build(codes)
    prescribed = system.prescribe(codes)
    if all_ambient:
        subgroups = system.ambient.subgroups
    else:
        subgroups = system.classes
    for label, row in sets.ordinary.items():
        assert row and min(row.values()) > 0
        for subgroup in subgroups:
            target = prescribed[label].get(system.ambient.representative(subgroup), 0)
            assert system.mark(sets.virtual[label], subgroup) == sets.scale * target
            assert system.mark(row, subgroup) == (
                sets.scale * target + system.mark(sets.padding, subgroup)
            )
    for h in system.classes:
        for n in system.slopes:
            assert sets.padding.get(h, 0) == sets.padding.get(system.graph_twist(h, n), 0)

    subgroup_counts = []
    states = tuple(product(codes, system.slopes))
    for h in system.base.subgroups:
        divisor = gcd(system.q, len(h))
        active = system.descends(codes, divisor)
        actual = {
            (label, n): system.restriction(sets.ordinary[label], h, n)
            for label, n in states
        }
        padding = [system.restriction(sets.padding, h, n) for n in system.slopes]
        assert all(signature == padding[0] for signature in padding)
        for label, n in states:
            signature = actual[label, n]
            for k in system.base.subgroups:
                if k <= h:
                    actual_mark = sum(
                        count * sum(
                            k <= system.base.conjugate(stabilizer, x)
                            for x in h
                        ) // len(stabilizer)
                        for stabilizer, count in signature.items()
                    )
                    assert system.mark(sets.ordinary[label], system.graph(k, n)) == actual_mark
        for a, b in product(states, repeat=2):
            expected = not active or codes[a[0]][a[1]] == codes[b[0]][b[1]]
            assert (actual[a] == actual[b]) == expected
            if not expected:
                assert system.mark(sets.ordinary[a[0]], system.graph(h, a[1])) != (
                    system.mark(sets.ordinary[b[0]], system.graph(h, b[1]))
                )
        subgroup_counts.append((len(h), len({frozenset(v.items()) for v in actual.values()})))
    sizes = {label: system.mark(row, frozenset({0})) for label, row in sets.ordinary.items()}
    scopes = f"{len(subgroups)} ambient subgroups" if all_ambient else f"{len(subgroups)} graph classes"
    print(f"{name}: |Gamma|={len(system.ambient)}, {scopes}, scale={sets.scale}, sizes={sizes}")
    print(f"  (|H|, restriction classes) {subgroup_counts}")
    return sets


def check_adversarial(system, codes):
    h = frozenset({0, 2})
    n = (0,)
    assert system.descends({"A": codes["A"]}, 2)
    assert not system.descends({"B": codes["B"]}, 2)
    prescribed = {
        label: system.prescribe({label: row})[label] for label, row in codes.items()
    }
    wrong = system.compile_marks(prescribed)
    assert codes["A"][n] == codes["B"][n]
    assert system.restriction(wrong.ordinary["A"], h, n) != (
        system.restriction(wrong.ordinary["B"], h, n)
    )
    counts = tuple(system.mark(wrong.ordinary[label], system.graph(h, n)) for label in ("A", "B"))
    print(f"per-label consistency falsely separates equal codes by order-two marks {counts}")


def check_gate(system):
    """Inflate 2[point] - [regular C2-set] and multiply signed sets."""
    root = system.base.full
    graph0 = system.graph(root, (0,))
    graph1 = system.graph(root, (1,))
    trivial = frozenset({0})
    arbitrary_padding = {graph0: 1}
    assert system.restriction(arbitrary_padding, root, (0,)) != (
        system.restriction(arbitrary_padding, root, (1,))
    )
    print("an unsymmetrized common orbit distinguishes graph slopes on its own")

    constant_codes = table_for(system.slopes, A=(1,) * 4, B=(2,) * 4)
    sets = system.build(constant_codes)
    assert system.mark(sets.ordinary["A"], trivial) != system.mark(sets.ordinary["B"], trivial)
    kernel = frozenset(x for x in system.ambient.elements if system.decode(x)[1] == 0)
    gated_marks = {}
    for label, row in sets.virtual.items():
        counts = Counter()
        for stabilizer, multiplicity in row.items():
            counts[stabilizer] += 2 * multiplicity
            inside = stabilizer & kernel
            copies = (2 * len(inside)) // len(stabilizer)
            counts[system.ambient.representative(inside)] -= copies * multiplicity
        assert system.mark(counts, trivial) == 0
        for graph in (graph0, graph1):
            assert system.mark(counts, graph) == 2 * system.mark(row, graph)
        gated_marks[label] = {h: system.mark(counts, h) for h in system.classes}
    padded = system.compile_marks(gated_marks)
    left, right = (padded.ordinary[label] for label in ("A", "B"))
    assert system.mark(left, trivial) == system.mark(right, trivial) > 0
    for n in system.slopes:
        assert system.restriction(left, root, n) != system.restriction(right, root, n)
    print("the signed C2 gate gives equal degrees after repadding and retains distinct top marks")


def check_all_binary_partitions(system):
    states = tuple(product(("A", "B"), system.slopes))
    for values in product(range(2), repeat=len(states)):
        codes = {"A": {}, "B": {}}
        for (label, n), value in zip(states, values):
            codes[label][n] = value
        sets = system.build(codes)
        for h in system.base.subgroups:
            active = system.descends(codes, gcd(system.q, len(h)))
            classes = {
                (label, n): system.restriction(sets.ordinary[label], h, n)
                for label, n in states
            }
            for a, b in product(states, repeat=2):
                equal = not active or codes[a[0]][a[1]] == codes[b[0]][b[1]]
                assert (classes[a] == classes[b]) == equal
    print("all 256 two-label binary code tables agree with actual D8 restrictions")


def main():
    d8 = DisconnectedCodes(cyclic(2), 4, 1)
    parity = table_for(d8.slopes, A=(1, 2, 1, 2), B=(2, 1, 2, 1))
    sets = check_example("C2, q=4 (dihedral)", d8, parity, all_ambient=True)
    rotation, reflection = d8.encode((1,), 0), d8.encode((0,), 1)
    assert d8.ambient.conjugate(frozenset({rotation}), reflection) == {d8.ambient.inverses[rotation]}
    identity = frozenset({0})
    cycle_types = []
    for label in ("A", "B"):
        for n in ((0,), (1,)):
            signature = d8.restriction(sets.ordinary[label], d8.base.full, n)
            cycle_types.append((signature[d8.base.full], signature[identity]))
    assert cycle_types == [(4, 10), (8, 8), (8, 8), (4, 10)]
    print(f"  (fixed points, two-cycles) at A0, A1, B0, B1: {cycle_types}")
    check_gate(d8)
    check_all_binary_partitions(d8)

    two_coordinates = DisconnectedCodes(cyclic(2), 2, 2)
    codes = table_for(two_coordinates.slopes, A=(1, 2, 1, 3), B=(3, 1, 2, 3))
    check_example("C2, q=2, r=2", two_coordinates, codes, all_ambient=True)

    order_27 = DisconnectedCodes(cyclic(3), 3, 1)
    codes = table_for(order_27.slopes, A=(1, 2, 3), B=(3, 1, 2))
    check_example("C3, q=3", order_27, codes, all_ambient=True)

    order_256 = DisconnectedCodes(cyclic(4), 4, 1)
    codes = table_for(order_256.slopes, A=(1, 2, 1, 2), B=(1, 2, 3, 4))
    check_example("C4, q=4", order_256, codes)
    check_adversarial(order_256, codes)

    nonabelian_base = DisconnectedCodes(symmetric_three(), 2, 1)
    codes = table_for(nonabelian_base.slopes, A=(1, 2), B=(2, 1), C=(3, 3))
    check_example("S3, q=2", nonabelian_base, codes)


if __name__ == "__main__":
    main()
