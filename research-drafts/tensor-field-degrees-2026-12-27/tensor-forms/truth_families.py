"""Construct finite multiplier truth families on three sites.

Questions are numbered from zero and sets are stored as integer bitmasks.
A list is a dictionary of multiplicities indexed by binary Brauer colors:
bit i records the order-two class supported at the ith pair of primes.
All model arrays have rational full labels and pair degrees (2, 2, 2).
Their product lists use XOR convolution, since the Brauer colors add.
"""

from collections import Counter
from itertools import combinations
from math import isqrt


def sign(character, color):
    return 1 - 2 * ((character & color).bit_count() % 2)


def walsh(distribution, rank):
    """Exact Fourier coefficients of a colored list, indexed by characters."""
    return tuple(sum(n * sign(character, color) for color, n in distribution.items())
                 for character in range(1 << rank))


def convolve(left, right):
    """Multiply two colored lists directly, keeping their full multiplicities."""
    output = Counter()
    for a, n in left.items():
        for b, m in right.items():
            output[a ^ b] += n * m
    return {color: n for color, n in output.items() if n}


def intersection_family(universe, generators):
    """Close under intersections, including the empty intersection."""
    result = {universe}
    for generator in generators:
        result |= {value & generator for value in result}
    return frozenset(result)


def meet_irreducibles(universe, family):
    """The nonempty proper members irreducible under intersection."""
    result = []
    for member in sorted(family - {0, universe}):
        intersection = universe
        for upper in family:
            if member != upper and member & upper == member:
                intersection &= upper
        if intersection != member:
            result.append(member)
    return tuple(result)


def _primes(count):
    found = []
    n = 2
    while len(found) < count:
        if all(n % p for p in found if p <= isqrt(n)):
            found.append(n)
        n += 1
    return found


class TruthFamily:
    """The meet-irreducible construction, with explicit comparison witnesses."""

    pair_degrees = (2, 2, 2)

    def __init__(self, questions, family):
        if type(questions) is not int or questions < 0:
            raise ValueError("the question count must be a nonnegative integer")
        self.questions = questions
        self.universe = (1 << questions) - 1
        self.family = frozenset(family)
        if any(type(mask) is not int or mask < 0 or mask > self.universe for mask in self.family):
            raise ValueError("each family member must be a question bitmask")
        if not {0, self.universe} <= self.family:
            raise ValueError("the family must contain the empty set and the full set")
        if any((a & b) not in self.family for a, b in combinations(self.family, 2)):
            raise ValueError("the family must be closed under intersections")
        self.irreducibles = meet_irreducibles(self.universe, self.family)
        self.rank = len(self.irreducibles).bit_length()
        self.constant = len(self.irreducibles) + 1
        self.label_count = self.constant * (1 << self.rank)
        self.characters = dict(zip(self.irreducibles, range(1, len(self.irreducibles) + 1)))
        self.multipliers = tuple(self._colored_sum({chi: 1 for member, chi in self.characters.items()
                                                   if not (member & (1 << i))}) for i in range(questions))
        # One further independent color is reserved for the empty agreement witness.
        primes = _primes(2 * (self.rank + 1))
        self.places = tuple(zip(primes[::2], primes[1::2]))

    def _colored_sum(self, characters):
        return {a: self.constant + sum(coefficient * sign(chi, a) for chi, coefficient in characters.items())
                for a in range(1 << self.rank)}

    def witness(self, agreement):
        """Return two lists of the common format with this exact agreement mask."""
        if agreement not in self.family:
            raise ValueError("this agreement mask is outside the family")
        if agreement == 0:
            return {0: self.label_count}, {1 << self.rank: self.label_count}
        positive = {chi: 1 for member, chi in self.characters.items() if agreement & member == agreement}
        return self._colored_sum(positive), self._colored_sum({chi: -1 for chi in positive})

    def agreements(self, left, right):
        """Measure the exact agreement mask by direct colored multiplication."""
        return sum(1 << i for i, multiplier in enumerate(self.multipliers)
                   if convolve(multiplier, left) == convolve(multiplier, right))

    def closure(self, required):
        """Return the smallest attainable mask containing the required questions."""
        if type(required) is not int or not 0 <= required <= self.universe:
            raise ValueError("required questions must form a valid bitmask")
        if required == 0:
            return 0
        answer = self.universe
        for member in self.irreducibles:
            if member & required == required:
                answer &= member
        return answer

    def ramified_places(self, color):
        """Finite places where this triangle color has invariant 1/2 at each pair."""
        if type(color) is not int or not 0 <= color < (1 << len(self.places)):
            raise ValueError("color is outside the supplied Brauer basis")
        return tuple(p for i, pair in enumerate(self.places) if color & (1 << i) for p in pair)
