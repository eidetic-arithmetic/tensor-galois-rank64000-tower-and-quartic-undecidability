"""Finite word constraints and explicit indicator witnesses for arbitrary supports.

Site alphabets and relations are supplied as finite tables. Word values are
coordinates in natural quotients of the alternating word functors E and O.
The abelian quotient of exponent lcm(1,...,n) is the full universal level for
n <= 5. A list of finite group tables gives the quotient tested by those groups;
if the list includes all types of order <= n, it gives the full level n.
"""

from dataclasses import dataclass
from functools import cached_property
from itertools import product
from math import lcm


@dataclass(frozen=True)
class FiniteGroup:
    """Multiplication table with identity numbered zero."""

    table: tuple

    def __post_init__(self):
        size = len(self.table)
        entries = set(range(size))
        if (not size or self.table[0] != tuple(range(size)) or any(
            set(row) != entries or len(row) != size or row[0] != a
            for a, row in enumerate(self.table)
        )):
            raise ValueError("expected a group table with identity zero")
        if any(
            self.table[self.table[a][b]][c] != self.table[a][self.table[b][c]]
            for a, b, c in product(range(size), repeat=3)
        ):
            raise ValueError("multiplication must be associative")

    def __len__(self):
        return len(self.table)


class WordLevel:
    def __init__(self, *, exponent=1, groups=()):
        if exponent < 1:
            raise ValueError("exponent must be positive")
        self.exponent = exponent
        self.groups = tuple(groups)
        self._spaces = {}

    @classmethod
    def universal_abelian(cls, n):
        if n not in range(1, 6):
            raise ValueError("the universal quotient is abelian only at levels 1–5")
        return cls(exponent=lcm(*range(1, n + 1)))

    def words(self, alphabet):
        alphabet = tuple(alphabet)
        if alphabet not in self._spaces:
            self._spaces[alphabet] = WordSpace(self, alphabet)
        return self._spaces[alphabet]


class WordSpace:
    """Use even coordinates for both E and the right coset O = E[origin]."""

    def __init__(self, level, alphabet):
        if not alphabet or len(set(alphabet)) != len(alphabet):
            raise ValueError("expected a nonempty alphabet without repetitions")
        self.alphabet = alphabet
        self.origin = alphabet[0]
        self.exponent = level.exponent
        rank = len(alphabet) - 1
        self.rank = rank
        self.tables = tuple(
            group.table
            for group in level.groups
            for _ in range(len(group) ** rank)
        )
        rows = tuple(
            row
            for group in level.groups
            for row in product(range(len(group)), repeat=rank)
        )
        self.identity = (0,) * (rank + len(rows))
        self.letters = {self.origin: self.identity}
        for j, a in enumerate(alphabet[1:]):
            abelian = tuple(int(i == j) % self.exponent for i in range(rank))
            self.letters[a] = abelian + tuple(row[j] for row in rows)
        self.inverse_letters = {
            a: tuple(-v % self.exponent for v in g[:rank]) + tuple(
                table[v].index(0) for table, v in zip(self.tables, g[rank:])
            )
            for a, g in self.letters.items()
        }

    def multiply(self, first, second):
        return tuple(
            (a + b) % self.exponent
            for a, b in zip(first[:self.rank], second[:self.rank])
        ) + tuple(
            table[a][b] for table, a, b in zip(
                self.tables, first[self.rank:], second[self.rank:]
            )
        )

    def difference(self, a, b):
        return self.multiply(self.letters[a], self.inverse_letters[b])

    def append(self, even, a):
        """Append the one-letter word [a] to a word of even parity."""
        return self.multiply(even, self.letters[a])

    def remove(self, odd, a):
        return self.multiply(odd, self.inverse_letters[a])

    def evaluate(self, word):
        """Evaluate an alternating sequence of letters, starting positive."""
        state = self.identity
        stop = len(word) - len(word) % 2
        for i in range(0, stop, 2):
            state = self.multiply(state, self.difference(word[i], word[i + 1]))
        return self.append(state, word[-1]) if stop < len(word) else state

    @cached_property
    def representatives(self):
        """An ordinary even representative for every state."""
        if not self.tables:
            return {
                state: tuple(
                    a for letter, count in zip(self.alphabet[1:], state)
                    for _ in range(count) for a in (letter, self.origin)
                )
                for state in product(range(self.exponent), repeat=self.rank)
            }
        out = {self.identity: ()}
        queue = [self.identity]
        for state in queue:
            for a in self.alphabet[1:]:
                new = self.append(state, a)
                if new not in out:
                    out[new] = out[state] + (a, self.origin)
                    queue.append(new)
        return out

    def project(self, state, target, mapping, *, odd):
        representative = self.representatives[state]
        if odd:
            representative += (self.origin,)
        return target.evaluate(tuple(mapping[a] for a in representative))

    def fixed(self, actions, *, odd):
        return frozenset(
            state for state in self.representatives
            if all(self.project(state, self, action, odd=odd) == state
                   for action in actions)
        )


def word_image(left, right, relation):
    """Compute both pair images from generators, without enumerating E(R)."""
    identity = (left.identity, right.identity)
    relation = tuple(relation)
    if not relation:
        return frozenset((identity,)), frozenset()
    a0, b0 = relation[0]
    generators = tuple((left.difference(a, a0), right.difference(b, b0))
                       for a, b in relation[1:])
    seen = {identity}
    queue = [identity]
    for x, y in queue:
        for g, h in generators:
            new = (left.multiply(x, g), right.multiply(y, h))
            if new not in seen:
                seen.add(new)
                queue.append(new)
    odd = frozenset((left.append(x, a0), right.append(y, b0)) for x, y in seen)
    return frozenset(seen), odd


def components(relation):
    """Return the two participating-letter maps to bipartite components."""
    adjacency = {}
    for a, b in relation:
        adjacency.setdefault((0, a), set()).add((1, b))
        adjacency.setdefault((1, b), set()).add((0, a))
    maps = ({}, {})
    count = 0
    for side, first in adjacency:
        if first in maps[side]:
            continue
        queue = [(side, first)]
        maps[side][first] = count
        for vertex in queue:
            for other, letter in adjacency[vertex]:
                if letter not in maps[other]:
                    maps[other][letter] = count
                    queue.append((other, letter))
        count += 1
    return maps


def component_image(level, left, right, relation, *, odd):
    """Alternative pair image via participation and equal component words.

    Using a section of each reduction to components, ordinary lifts with the
    same finite component reading can be adjusted to agree as ordinary words.
    Thus the component test works in these finite natural quotients as well.
    """
    maps = components(relation)
    if not maps[0]:
        return frozenset() if odd else frozenset(((left.identity, right.identity),))
    component_space = level.words(tuple(sorted(set(maps[0].values()))))
    partitions = []
    for space, mapping in zip((left, right), maps):
        participating = level.words(tuple(a for a in space.alphabet if a in mapping))
        inclusion = {a: a for a in participating.alphabet}
        groups = {}
        for state in participating.representatives:
            c = participating.project(state, component_space, mapping, odd=odd)
            original = participating.project(state, space, inclusion, odd=odd)
            groups.setdefault(c, []).append(original)
        partitions.append(groups)
    return frozenset(
        (x, y)
        for c, xs in partitions[0].items()
        for x, y in product(xs, partitions[1].get(c, ()))
    )


@dataclass(frozen=True)
class SupportEdge:
    i: int
    j: int
    relation: tuple
    subgroup: frozenset = frozenset({0})
    character: object = 1
    extension_order: int = 2

    @classmethod
    def order_two(cls, i, j, relation, *, subgroup=frozenset({0})):
        return cls(i, j, tuple(relation), frozenset(subgroup))

    @classmethod
    def trivial(cls, i, j, relation, *, subgroup=frozenset({0})):
        return cls(i, j, tuple(relation), frozenset(subgroup), 0, 1)


class SupportSystem:
    """Five finite G-alphabets and the representative (i,j,J,chi) supports.

    actions[g][i] has the images of alphabet i in alphabet order. Supply all
    group elements starting with the identity. Subgroups are sets of these
    indices. Group laws and character extensions are furnished by the caller.
    The optional Fourier-table validation assumes complete trivial supports.
    """

    def __init__(self, alphabets, edges, actions=None):
        self.alphabets = tuple(tuple(a) for a in alphabets)
        if len(self.alphabets) != 5 or any(not a or len(a) != len(set(a))
                                          for a in self.alphabets):
            raise ValueError("expected five nonempty alphabets without repetitions")
        self.edges = tuple(edges)
        self.actions = tuple(tuple(tuple(row) for row in action) for action in
                             (actions if actions is not None else (self.alphabets,)))
        if not self.actions or self.actions[0] != self.alphabets:
            raise ValueError("the first action must be the identity")
        if any(len(action) != 5 or any(
            len(a) != len(b) or set(a) != set(b)
            for a, b in zip(action, self.alphabets)
        ) for action in self.actions):
            raise ValueError("every action must permute each alphabet")
        self.maps = tuple(tuple(dict(zip(a, b)) for a, b in zip(self.alphabets, action))
                          for action in self.actions)
        for edge in self.edges:
            if not 0 <= edge.i < edge.j < 5 or edge.extension_order < 1:
                raise ValueError("invalid edge endpoints or character order")
            if 0 not in edge.subgroup or not edge.subgroup <= set(range(len(self.actions))):
                raise ValueError("invalid subgroup indices")
            left = self.fixed_letters(edge.i, edge.subgroup)
            right = self.fixed_letters(edge.j, edge.subgroup)
            if any(a not in left or b not in right for a, b in edge.relation):
                raise ValueError("relation must use subgroup-fixed endpoint letters")

    def fixed_letters(self, i, subgroup):
        return tuple(a for a in self.alphabets[i]
                     if all(self.maps[g][i][a] == a for g in subgroup))

    def validate_auxiliary_supports(self):
        trivial = {(e.i, e.j, e.subgroup): set(e.relation)
                   for e in self.edges if e.character == 0}
        for i in range(5):
            for j in range(i + 1, 5):
                rectangle = set(product(self.alphabets[i], self.alphabets[j]))
                if trivial.get((i, j, frozenset({0}))) != rectangle:
                    raise ValueError("trivial support over the splitting field must be full")
        for edge in self.edges:
            own = (edge.i, edge.j, edge.subgroup)
            if own not in trivial or any(
                not set(edge.relation) <= support
                for (i, j, subgroup), support in trivial.items()
                if (i, j) == (edge.i, edge.j) and subgroup <= edge.subgroup
            ):
                raise ValueError("support inclusion into an auxiliary table failed")

    def check(self, level):
        return FiniteLevelTest(self, level)


class FiniteLevelTest:
    def __init__(self, system, level):
        self.system = system
        self.spaces = tuple(level.words(a) for a in system.alphabets)
        self.images = tuple(
            word_image(self.spaces[e.i], self.spaces[e.j], e.relation)
            for e in system.edges
        )
        self.fixed_domains = tuple(tuple(
            space.fixed(tuple(action[i] for action in system.maps), odd=odd)
            for i, space in enumerate(self.spaces)
        ) for odd in (False, True))

    def assignments(self, *, odd=True):
        """Generate fixed vertex tuples with lifts at every edge."""
        edges = tuple(
            (e.i, e.j, images[int(odd)])
            for e, images in zip(self.system.edges, self.images)
        )
        domains = self.fixed_domains[int(odd)]
        assigned = {}

        def visit():
            remaining = {}
            for i, domain in enumerate(domains):
                if i not in assigned:
                    remaining[i] = {
                        x for x in domain
                        if all(
                            not (i == a and b in assigned) or (x, assigned[b]) in allowed
                            for a, b, allowed in edges
                        ) and all(
                            not (i == b and a in assigned) or (assigned[a], x) in allowed
                            for a, b, allowed in edges
                        )
                    }
            if not remaining:
                yield tuple(assigned[i] for i in range(5))
                return
            i = min(remaining, key=lambda j: (len(remaining[j]), j))
            for x in sorted(remaining[i]):
                assigned[i] = x
                yield from visit()
                del assigned[i]

        yield from visit()

    def solution(self):
        return next(self.assignments(), None)

    def witness(self):
        if self.solution() is not None:
            raise ValueError("this level has a compatible odd tuple")
        if any(not domain for domain in self.fixed_domains[True]):
            raise ValueError("an odd state set lacks a fixed state; use the preliminary letter test")
        return IndicatorWitness(self)


@dataclass(frozen=True)
class IndicatorWitness:
    """Literal state groups/torsors and zero-one matrices at a failed level."""

    test: FiniteLevelTest

    @property
    def state_sets(self):
        return tuple(tuple(space.representatives) for space in self.test.spaces)

    @property
    def vertex_values(self):
        return self.test.fixed_domains

    @property
    def edge_repetitions(self):
        return tuple(e.extension_order for e in self.test.system.edges)

    @property
    def indicators(self):
        """Sparse matrices as sets of pairs with entry one, even before odd."""
        return self.test.images

    def compare(self, i, a, even):
        return a, self.test.spaces[i].append(even, a)

    def verify(self):
        """Check all local support equations, action and the strict discrepancy."""
        for i, space in enumerate(self.test.spaces):
            states = set(space.representatives)
            for a in space.alphabet:
                assert {space.append(x, a) for x in states} == states
                assert all(space.remove(space.append(x, a), a) == x for x in states)
                for action in self.test.system.maps:
                    assert all(
                        space.project(space.append(x, a), space, action[i], odd=True)
                        == space.append(space.project(x, space, action[i], odd=False), action[i][a])
                        for x in states
                    )
        for edge, (even, odd) in zip(self.test.system.edges, self.indicators):
            left, right = self.test.spaces[edge.i], self.test.spaces[edge.j]
            for parity, image in enumerate((even, odd)):
                fixed = [
                    space.fixed(tuple(self.test.system.maps[g][i] for g in edge.subgroup),
                                odd=bool(parity))
                    for i, space in ((edge.i, left), (edge.j, right))
                ]
                assert all(x in fixed[0] and y in fixed[1] for x, y in image)
            for a, b in edge.relation:
                assert {(left.append(x, a), right.append(y, b)) for x, y in even} == odd
        left = sum(1 for _ in self.test.assignments(odd=False))
        right = sum(1 for _ in self.test.assignments())
        assert left > right == 0
        return left, right


def order_two_lists(left, right, support):
    """Give Brauer colors 0, alpha with alpha of order two at every context.

    The trivial Fourier table is constantly 2. The character sending alpha
    to 1/2 has entry 2 on support and 0 elsewhere.
    """
    left, right = tuple(left), tuple(right)
    support = set(support)
    rectangle = set(product(left, right))
    if not support <= rectangle:
        raise ValueError("support extends outside the fixed-letter rectangle")
    return {(a, b): (0, 0 if (a, b) in support else 1)
            for a, b in product(left, right)}
