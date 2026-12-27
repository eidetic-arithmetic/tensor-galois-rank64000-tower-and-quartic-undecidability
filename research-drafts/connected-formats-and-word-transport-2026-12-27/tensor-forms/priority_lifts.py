"""Weighted tree bases and their free-group lifts for small string alphabets.

Letters are positions in the partition rows, numbered from zero. Free words
use (generator, sign) pairs. Raw generators are strings and the new generators
are paths of rooted tree letters. The first partition is processed before all
other readings. Its entry in q is used in the depth bound, not the tree order.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from operator import index

from marginal_replays import finverse, free_reduce


@dataclass(frozen=True)
class TreeLetter:
    parent: int | None
    child: int
    label: int | None
    support: frozenset[int]


def charged_slots(path, reading):
    """Positions where the path indicator varies within a reading class."""
    positions = []
    for i, letter in enumerate(path):
        inside = {reading[j] for j in letter.support}
        if any(value in inside for j, value in enumerate(reading) if j not in letter.support):
            positions.append(i)
    return tuple(positions)


class PriorityLifts:
    """Construct C from raw strings and E from paths, with E(C(w)) = w."""

    def __init__(self, partitions, q, length, *, letter_order=None, weighted=True):
        self.partitions = tuple(tuple(row) for row in partitions)
        self.q = tuple(index(value) for value in q)
        self.length = index(length)
        if len(self.partitions) != len(self.q) or not self.q or min(self.q) < 1:
            raise ValueError("supply one positive q per partition, starting with kappa")
        self.rank = len(self.partitions[0])
        if not self.rank or any(len(row) != self.rank for row in self.partitions):
            raise ValueError("partitions must use the same nonempty alphabet")
        if self.length < 0:
            raise ValueError("string length must be nonnegative")
        self.letter_order = tuple(range(self.rank) if letter_order is None else letter_order)
        if sorted(self.letter_order) != list(range(self.rank)):
            raise ValueError("letter order must be a permutation of the alphabet")
        self.weighted = weighted
        self._trees = {}

    def priority(self, counts):
        """Partition order for the next slot, including kappa first."""
        remaining = range(1, len(self.q))
        if self.weighted:
            remaining = sorted(remaining, key=lambda i: Fraction(counts[i] + 1, self.q[i]))
        return (0, *remaining)

    def _tree(self, priority):
        if priority in self._trees:
            return self._trees[priority]
        components = list(range(self.rank))
        neighbors = [[] for _ in components]

        def representative(i):
            while components[i] != i:
                i = components[i]
            return i

        for label in (*priority, None):
            for a, b in combinations(self.letter_order, 2):
                if label is not None and self.partitions[label][a] != self.partitions[label][b]:
                    continue
                first, second = representative(a), representative(b)
                if first != second:
                    components[second] = first
                    neighbors[a].append((b, label))
                    neighbors[b].append((a, label))

        def orient(child, parent=None, label=None):
            support = {child}
            descendants = []
            for next_child, next_label in neighbors[child]:
                if next_child != parent:
                    branch = orient(next_child, child, next_label)
                    support.update(branch[0].support)
                    descendants.extend(branch)
            return (TreeLetter(parent, child, label, frozenset(support)), *descendants)

        tree = orient(self.letter_order[0])
        self._trees[priority] = tree
        return tree

    def _paths(self, raw=None):
        def extend(path, counts):
            if len(path) == self.length:
                yield path
                return
            for letter in self._tree(self.priority(counts)):
                if raw is None or raw[len(path)] in letter.support:
                    next_counts = counts.copy()
                    if letter.label is not None:
                        next_counts[letter.label] += 1
                    yield from extend(path + (letter,), next_counts)

        yield from extend((), [0] * len(self.q))

    def paths(self):
        """List all basis paths in the depth-first order defining C."""
        return self._paths()

    def encode_generator(self, raw):
        """Apply C to one raw string, supplied as a tuple of letters."""
        if len(raw) != self.length or any(letter not in range(self.rank) for letter in raw):
            raise ValueError("raw string does not match the shape")
        return tuple((path, 1) for path in self._paths(raw))

    def lift_generator(self, path):
        """Apply E by taking multiplicative differences from left to right."""
        if len(path) != self.length:
            raise ValueError("path does not match the shape")

        def evaluate(i, suffix):
            if i < 0:
                return ((suffix, 1),)
            letter = path[i]
            child = evaluate(i - 1, (letter.child,) + suffix)
            if letter.parent is None:
                return child
            parent = evaluate(i - 1, (letter.parent,) + suffix)
            return free_reduce(finverse(parent) + child)

        return evaluate(self.length - 1, ())

    def encode(self, word):
        """Apply C to a raw free-group word."""
        return self._substitute(word, self.encode_generator)

    def lift(self, word):
        """Apply E to a free-group word on the basis paths."""
        return self._substitute(word, self.lift_generator)

    @staticmethod
    def _substitute(word, image):
        def blocks():
            for generator, sign in word:
                if sign == 1:
                    yield from image(generator)
                elif sign == -1:
                    yield from finverse(image(generator))
                else:
                    raise ValueError("free-group signs must be 1 or -1")

        return free_reduce(blocks())
