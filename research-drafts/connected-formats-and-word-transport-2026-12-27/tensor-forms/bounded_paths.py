"""Bounded path replay using a class-two color quotient and signed edge flow.

Words are tuples of signed positive integers. The color group is free of
class two and exponent three. Consequently the operation retains every
assignment to a finite group of class at most two and exponent dividing
three. The flow state is computed along the input, without enumerating
the extended quotient.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import chain, permutations
from math import prod
from operator import index

from marginal_replays import inverse
from word_marginals import reduce_word


@dataclass(frozen=True, order=True)
class ColorPoint:
    """Sparse vector and exterior coordinates over the field of three elements."""

    linear: tuple = ()
    central: tuple = ()

    @classmethod
    def coordinates(cls, linear, central):
        return cls(tuple(sorted((a, x % 3) for a, x in linear.items() if x % 3)),
                   tuple(sorted((a, b, x % 3) for (a, b), x in central.items() if x % 3)))

    def __mul__(self, other):
        linear = Counter(dict(self.linear))
        linear.update(dict(other.linear))
        central = Counter({(a, b): x for a, b, x in self.central})
        central.update({(a, b): x for a, b, x in other.central})
        # Half the exterior product, in characteristic three.
        for a, x in self.linear:
            for b, y in other.linear:
                if a < b:
                    central[a, b] += 2 * x * y
                elif b < a:
                    central[b, a] -= 2 * x * y
        return self.coordinates(linear, central)

    def inverse(self):
        return self.coordinates({a: -x for a, x in self.linear},
                                {(a, b): -x for a, b, x in self.central})

    def delete(self, color):
        return ColorPoint(tuple((a, x) for a, x in self.linear if a != color),
                          tuple((a, b, x) for a, b, x in self.central if color not in (a, b)))

    def coset(self, color):
        """Key for the left coset qH, invariant under right multiplication by H."""
        return self * self.delete(color).inverse()

    def support(self):
        return {a for a, _ in self.linear} | {c for a, b, _ in self.central for c in (a, b)}

    def rename(self, mapping):
        central = {}
        for a, b, value in self.central:
            x, y = mapping[a], mapping[b]
            central[min(x, y), max(x, y)] = value if x < y else -value
        return self.coordinates({mapping[a]: x for a, x in self.linear}, central)

    def representative(self):
        """A word on the essential support, using the current color order."""
        letters = tuple(a if exponent == 1 else -a for a, exponent in self.linear)
        correction = self * evaluate_colors(letters).inverse()
        factors = [letters]
        for a, b, value in correction.central:
            commutator = (a, b, -a, -b)
            factors.append(commutator if value == 1 else inverse(commutator))
        return reduce_word(chain.from_iterable(factors))


IDENTITY = ColorPoint()


def evaluate_colors(word):
    point = IDENTITY
    for signed in word:
        point *= ColorPoint(((abs(signed), 1 if signed > 0 else 2),))
    return point


@dataclass(frozen=True, order=True)
class FlowState:
    """Endpoint and coefficients of positive Cayley graph edges."""

    endpoint: ColorPoint = IDENTITY
    flow: tuple = ()

    def step(self, signed, modulus):
        color, sign = abs(signed), 1 if signed > 0 else -1
        end = self.endpoint * ColorPoint(((color, sign % 3),))
        start = self.endpoint if sign > 0 else end
        flow = Counter({(q, y): value for q, y, value in self.flow})
        flow[start, color] += sign
        return FlowState(end, tuple(sorted((q, y, x % modulus)
                                           for (q, y), x in flow.items() if x % modulus)))

    def support(self):
        colors = self.endpoint.support()
        for q, y, _ in self.flow:
            colors.update(q.support())
            colors.add(y)
        return colors

    def rename(self, mapping):
        return FlowState(self.endpoint.rename(mapping), tuple(sorted((q.rename(mapping), mapping[y], value)
                                                                    for q, y, value in self.flow)))


def _letter_map(word, mapping):
    return reduce_word(mapping[x] if x > 0 else -mapping[-x] for x in word)


def _lift(word, choose):
    def substitute():
        for signed in word:
            block = choose(abs(signed))
            yield from block if signed > 0 else inverse(block)

    return reduce_word(substitute())


def _return_primes(alphabet_size):
    primes = []
    for p in range(2, alphabet_size + 1):
        if all(p % q for q in primes):
            primes.append(p)
    return primes


@dataclass(frozen=True)
class PathReplay:
    state: FlowState
    loops: tuple
    terminal: tuple

    @property
    def word(self):
        return reduce_word(chain.from_iterable((*self.loops, self.terminal)))


class BoundedPaths:
    """An equivariant bounded operation on words over a fixed small color set.

    Transported operations use the same flow modulus and transported tree
    requirements. For an injection into a larger alphabet use a common
    modulus divisible by the primes of both permutation groups. The tree
    requirements are closed under prefixes and permutations automatically.
    """

    def __init__(self, alphabet, tree=(), *, modulus=None):
        self.alphabet = tuple(sorted({index(y) for y in alphabet}))
        if any(y <= 0 for y in self.alphabet):
            raise ValueError("colors must be positive integers")
        primes = _return_primes(len(self.alphabet))
        self.modulus = max(2, prod(primes)) if modulus is None else index(modulus)
        if self.modulus < 2 or any(self.modulus % p for p in primes):
            raise ValueError("the flow modulus must contain all return primes")
        self._fixed = {IDENTITY: ()}
        self._representatives = {}

        for vertex in tree:
            vertex = reduce_word(vertex)
            used = tuple(sorted({abs(y) for y in vertex}))
            if set(used) - set(self.alphabet):
                raise ValueError("a tree vertex uses unknown colors")
            for names in permutations(self.alphabet, len(used)):
                transported = _letter_map(vertex, dict(zip(used, names)))
                for length in range(1, len(transported) + 1):
                    prefix = transported[:length]
                    point = evaluate_colors(prefix)
                    if point.support() != {abs(y) for y in prefix} or self._fixed.setdefault(point, prefix) != prefix:
                        raise ValueError("the finite quotient does not separate the prescribed tree and deletions")

    @property
    def radius_bound(self):
        """An upper bound on projected path radius, including unreduced emissions."""
        n = len(self.alphabet)
        representative_bound = max(n + 2 * n * (n - 1), *map(len, self._fixed.values()))
        return 2 * representative_bound + 1

    def color_state(self, word):
        state = FlowState()
        for y in word:
            if abs(y) not in self.alphabet:
                raise ValueError("color not in the operation's alphabet")
            state = state.step(y, self.modulus)
        return state

    def representative(self, state):
        """Choose on the lexicographically least flow state in the orbit."""
        if state.endpoint in self._fixed:
            return self._fixed[state.endpoint]
        if state not in self._representatives:
            used = tuple(sorted(state.support()))
            standard = range(1, len(used) + 1)
            canonical, names = min((state.rename(dict(zip(names, standard))), names)
                                   for names in permutations(used))
            self._representatives[state] = _letter_map(canonical.endpoint.representative(), dict(zip(standard, names)))
        return self._representatives[state]

    def replay(self, word, colors):
        """Emit one coarse loop per signed step, then append the final lift."""
        if set(colors.values()) - set(self.alphabet):
            raise ValueError("input has a color outside the operation's alphabet")
        state = FlowState()
        registers = {}
        loops = []
        previous_rep = previous_lift = ()

        def register(point, y):
            return registers.get((point.coset(y), y), ())

        for signed in word:
            letter = abs(signed)
            y = colors[letter]
            before = state.endpoint
            state = state.step(y if signed > 0 else -y, self.modulus)
            after = state.endpoint
            left, right = before.coset(y), after.coset(y)
            if left != right:
                for coset, change in ((left, -letter), (right, letter)):
                    if coset != IDENTITY:
                        old = registers.get((coset, y), ())
                        registers[coset, y] = old[:-1] if old and old[-1] == -change else (*old, change)

            next_rep = self.representative(state)
            next_lift = _lift(next_rep, lambda a: register(after, a))
            if signed > 0:
                correction = _lift(previous_rep + (y,) + inverse(next_rep),
                                   lambda a: (letter,) if a == y else register(before, a))
                loop = previous_lift + (letter,) + inverse(next_lift) + inverse(correction)
            else:
                correction = _lift(next_rep + (y,) + inverse(previous_rep),
                                   lambda a: (letter,) if a == y else register(after, a))
                loop = correction + previous_lift + (-letter,) + inverse(next_lift)
            loops.append(reduce_word(loop))
            previous_rep, previous_lift = next_rep, next_lift
        return PathReplay(state, tuple(loops), previous_lift)

    def take(self, word, colors):
        """Return the reduced product of the emitted loops and terminal lift."""
        return self.replay(word, colors).word
