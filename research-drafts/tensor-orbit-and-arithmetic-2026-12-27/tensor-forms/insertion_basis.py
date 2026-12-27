"""Integral insertion families on a finite typed alphabet.

Pass an ordered basis at each slot type, using distinct letter names across
all types. A sparse vector is a dict ``(copy, word) -> integer`` with all
words in one shape. For example::

    alphabets = {'slot': ('a', 'b')}
    family = InsertionBasis(alphabets, [{(0, ('a',)): 2, (0, ('b',)): -2}])
    assert family.contains({(0, ('b', 'a')): 2, (0, ('b', 'b')): -2})

Copy 0 has highest priority, then fewer marked letters, then the largest
lexicographic word. ``intersect`` constructs a one-copy intersection, and
``graded_generators`` and ``loss_bound`` use the marked filtration of §33.
"""

from collections.abc import Mapping
from dataclasses import dataclass
from itertools import product
from math import gcd, prod
from operator import index


def _accumulate(target, source, scale):
    for term, coefficient in source.items():
        value = target.get(term, 0) + scale * coefficient
        if value:
            target[term] = value
        else:
            target.pop(term, None)


def _insert(vector, anchor, positions):
    result = {}
    for (copy, word), coefficient in vector.items():
        extended = list(anchor)
        for position, letter in zip(positions, word):
            extended[position] = letter
        result[copy, tuple(extended)] = coefficient
    return result


def _embedding(source, target):
    positions = []
    for position, letter in enumerate(target):
        if len(positions) == len(source):
            break
        if source[len(positions)] == letter:
            positions.append(position)
    return tuple(positions) if len(positions) == len(source) else None


def _overlaps(left, right):
    """All two placements with equal extended words and covering union."""
    pending = [(0, 0, (), (), ())]
    while pending:
        i, j, anchor, first, second = pending.pop()
        position = len(anchor)
        if i == len(left):
            remaining = right[j:]
            end_slots = tuple(range(position, position + len(remaining)))
            yield anchor + remaining, first, second + end_slots
            continue
        if j == len(right):
            remaining = left[i:]
            end_slots = tuple(range(position, position + len(remaining)))
            yield anchor + remaining, first + end_slots, second
            continue
        pending.append((i, j + 1, anchor + (right[j],), first, second + (position,)))
        pending.append((i + 1, j, anchor + (left[i],), first + (position,), second))
        if left[i] == right[j]:
            pending.append((i + 1, j + 1, anchor + (left[i],), first + (position,), second + (position,)))


def _bezout(a, b):
    """Return g, s, t for nonnegative a,b with g = s*a + t*b."""
    s, t, next_s, next_t = 1, 0, 0, 1
    while b:
        quotient, remainder = divmod(a, b)
        a, b = b, remainder
        s, next_s = next_s, s - quotient * next_s
        t, next_t = next_t, t - quotient * next_t
    return a, s, t


@dataclass(frozen=True)
class Placement:
    """A multiple of one inserted completed generator, in zero-based slots."""

    generator: int
    anchor: tuple
    positions: tuple
    multiplier: int


@dataclass(frozen=True)
class _Row:
    vector: dict
    copy: int
    word: tuple
    coefficient: int


class InsertionBasis:
    """Complete finite integral generators and reduce in any target shape."""

    def __init__(self, alphabets, generators, *, copies=1, marked=()):
        self.copies = index(copies)
        if self.copies < 1:
            raise ValueError('at least one copy is needed')
        self._alphabets = {slot: tuple(letters) for slot, letters in alphabets.items()}
        self._types = {}
        self._ranks = {}
        for slot, letters in self._alphabets.items():
            for rank, letter in enumerate(letters):
                if letter in self._types:
                    raise ValueError('letter names must be distinct across all bases')
                self._types[letter] = slot
                self._ranks[letter] = rank
        self._marked = frozenset(marked)
        if not self._marked.issubset(self._types):
            raise ValueError('marked letters must belong to the alphabet')
        self._rows = []
        for generator in generators:
            remainder = self._reduce(self._vector(generator))
            if remainder:
                self._append(remainder)
        self._seeds = tuple(row.vector for row in self._rows)
        self._complete()

    @classmethod
    def at_least(cls, alphabets, slot_generators, n, *, marked=()):
        """Build W_L(n) from sparse single-slot generators of each L_s.

        ``slot_generators[s]`` is an iterable of ``{letter: coefficient}``.
        The caller supplies direct-summand data when using filtration lemmas.
        """
        n = index(n)
        if n < 0:
            raise ValueError('threshold must be nonnegative')
        alphabets = {slot: tuple(letters) for slot, letters in alphabets.items()}
        choices = []
        for slot, generators in slot_generators.items():
            letters = set(alphabets[slot])
            for generator in generators:
                if not set(generator).issubset(letters):
                    raise ValueError('single-slot generator uses a letter of another type')
                integral = {letter: index(value) for letter, value in generator.items()}
                entries = [(letter, value) for letter, value in integral.items() if value]
                if entries:
                    choices.append(entries)

        def generators():
            for sources in product(choices, repeat=n):
                yield {
                    (0, tuple(letter for letter, _ in terms)):
                    prod(coefficient for _, coefficient in terms)
                    for terms in product(*sources)
                }

        return cls(alphabets, generators(), marked=marked)

    @property
    def generators(self):
        """The completed finite list, indexed by the placements in a certificate."""
        return tuple(row.vector.copy() for row in self._rows)

    def _vector(self, vector):
        if not isinstance(vector, Mapping):
            raise TypeError('a vector must be a sparse mapping')
        result = {}
        shape = None
        for (copy, word), coefficient in vector.items():
            copy, coefficient = index(copy), index(coefficient)
            if not 0 <= copy < self.copies:
                raise ValueError('copy number outside the family')
            if not isinstance(word, tuple) or any(letter not in self._types for letter in word):
                raise ValueError('each word must be a tuple of letters in the alphabet')
            if not coefficient:
                continue
            word_shape = tuple(self._types[letter] for letter in word)
            if shape is not None and word_shape != shape:
                raise ValueError('a vector must belong to a single shape')
            shape = word_shape
            result[copy, word] = coefficient
        return result

    def _degree(self, word):
        return sum(letter in self._marked for letter in word)

    def _priority(self, term):
        copy, word = term
        return -copy, -self._degree(word), tuple(self._ranks[letter] for letter in word)

    def _append(self, vector):
        copy, word = max(vector, key=self._priority)
        coefficient = vector[copy, word]
        if coefficient < 0:
            vector = {term: -value for term, value in vector.items()}
        self._rows.append(_Row(vector, copy, word, abs(coefficient)))

    def _cancellation(self, copy, word, target):
        divisor = 0
        combination = []
        for generator, row in enumerate(self._rows):
            if row.copy != copy:
                continue
            positions = _embedding(row.word, word)
            if positions is None:
                continue
            next_divisor, old_scale, new_scale = _bezout(divisor, row.coefficient)
            if next_divisor == divisor:
                continue
            combination = [
                (i, slots, value * old_scale) for i, slots, value in combination
                if value * old_scale
            ]
            combination.append((generator, positions, new_scale))
            divisor = next_divisor
            if target % divisor == 0:
                scale = target // divisor
                return tuple(Placement(i, word, slots, value * scale)
                             for i, slots, value in combination)
        return ()

    def _reduce(self, vector, certificate=None):
        while vector:
            copy, word = max(vector, key=self._priority)
            cancellation = self._cancellation(copy, word, vector[copy, word])
            if not cancellation:
                break
            for placement in cancellation:
                _accumulate(vector, self._expand(placement), -placement.multiplier)
            if certificate is not None:
                certificate.extend(cancellation)
        return vector

    def _expand(self, placement):
        return _insert(self._rows[placement.generator].vector,
                       placement.anchor, placement.positions)

    def _complete(self):
        second = 0
        while second < len(self._rows):
            right = self._rows[second]
            for first in range(second + 1):
                left = self._rows[first]
                if left.copy != right.copy:
                    continue
                if len(left.vector) == len(right.vector) == 1:
                    continue
                divisor = gcd(left.coefficient, right.coefficient)
                for word, first_slots, second_slots in _overlaps(left.word, right.word):
                    if first == second and first_slots >= second_slots:
                        continue
                    pair = {}
                    _accumulate(pair, _insert(left.vector, word, first_slots),
                                right.coefficient // divisor)
                    _accumulate(pair, _insert(right.vector, word, second_slots),
                                -left.coefficient // divisor)
                    remainder = self._reduce(pair)
                    if remainder:
                        self._append(remainder)
            # Existing zero reductions stay valid. Each new row creates new pairs.
            second += 1

    def reduce(self, vector):
        """Remove leading terms until a leading coefficient cannot be cancelled."""
        return self._reduce(self._vector(vector))

    def contains(self, vector):
        """Decide integral membership in the insertion family."""
        return not self.reduce(vector)

    def decompose(self, vector):
        """Return a certificate in completed generators, or None for nonmembers."""
        placements = []
        remainder = self._reduce(self._vector(vector), placements)
        return None if remainder else tuple(placements)

    def evaluate(self, placements):
        """Reconstruct a vector from the placements of a certificate."""
        value = {}
        for placement in placements:
            _accumulate(value, self._expand(placement), placement.multiplier)
        return value

    def intersect(self, *others):
        """Compute the intersection of one-copy families on this alphabet."""
        families = (self, *others)
        if any(family.copies != 1 or family._alphabets != self._alphabets for family in families):
            raise ValueError('intersection requires one-copy families on the same ordered bases')
        if not others or not self._seeds:
            return self
        for family in others:
            if not family._seeds:
                return InsertionBasis(self._alphabets, (), marked=self._marked)

        def generators():
            for vector in self._seeds:
                yield {(copy, word): value for copy in range(len(families))
                       for (_, word), value in vector.items()}
            for copy, family in enumerate(others):
                for vector in family._seeds:
                    yield {(copy, word): value for (_, word), value in vector.items()}

        combined = InsertionBasis(self._alphabets, generators(), copies=len(families))
        last_copy = len(families) - 1
        projected = (
            {(0, word): value for (_, word), value in row.vector.items()}
            for row in combined._rows if row.copy == last_copy
        )
        return InsertionBasis(self._alphabets, projected, marked=self._marked)

    def graded_generators(self):
        """Lowest marked parts generating gr(M) in the one-copy case."""
        if self.copies != 1:
            raise ValueError('graded output requires a one-copy marked order')
        return tuple({term: value for term, value in row.vector.items()
                      if self._degree(term[1]) == self._degree(row.word)}
                     for row in self._rows)

    def loss_bound(self):
        """Return a uniform h computed from the generator lengths for gr(M)."""
        if self.copies != 1:
            raise ValueError('the loss bound requires a one-copy marked order')
        return max((len(row.word) for row in self._rows), default=0)
