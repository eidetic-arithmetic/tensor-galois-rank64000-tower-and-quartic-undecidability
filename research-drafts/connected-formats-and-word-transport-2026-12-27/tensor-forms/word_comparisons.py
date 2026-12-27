"""Certifying decision for finite diagrams of exact alternating-word comparisons.

Alphabets, variables and permutation points are numbered from zero. A word is
a tuple of unsigned letter numbers, with implicit signs +,-,+,-,... . Words
can be supplied unreduced. A finite reading is specified by permutations of a
common finite set (any finite group embeds by its regular action).

The positive search enumerates words by maximum length. The negative search
enumerates simultaneous tests under every assignment into S_n, for increasing
n. Their work steps are dovetailed. Both searches use equality propagation
before branching. The finite products and the word enumeration can be very
large. Termination follows from exact alternating density in Word-Comparisons.
"""

from collections import deque
from dataclasses import dataclass
from itertools import count, permutations, product


Word = tuple[int, ...]
Permutation = tuple[int, ...]


@dataclass(frozen=True)
class Variable:
    size: int
    parity: int


@dataclass(frozen=True)
class Image:
    variable: int
    letters: tuple[int, ...]


@dataclass(frozen=True)
class Comparison:
    target_size: int
    left: Image | Word
    right: Image | Word


@dataclass(frozen=True)
class Assignment:
    degree: int
    images: tuple[Permutation, ...]

    def __post_init__(self):
        if self.degree < 1:
            raise ValueError("a permutation set must be nonempty")
        points = list(range(self.degree))
        if any(sorted(p) != points for p in self.images):
            raise ValueError("assignment contains an invalid permutation")


@dataclass(frozen=True)
class Reading:
    variable: int
    assignment: Assignment
    wanted: Permutation


@dataclass(frozen=True)
class Diagram:
    variables: tuple[Variable, ...]
    comparisons: tuple[Comparison, ...]
    readings: tuple[Reading, ...] = ()

    def __post_init__(self):
        for v in self.variables:
            if v.size < 0 or v.parity not in (0, 1):
                raise ValueError("a variable needs a nonnegative size and parity 0 or 1")
        for comparison in self.comparisons:
            size = comparison.target_size
            if size < 0:
                raise ValueError("a target needs a nonnegative size")
            for side in (comparison.left, comparison.right):
                if isinstance(side, Image):
                    variable = self.variable(side.variable)
                    if len(side.letters) != variable.size:
                        raise ValueError("a letter map must give every source letter an image")
                    letters = side.letters
                else:
                    letters = side
                if any(not 0 <= letter < size for letter in letters):
                    raise ValueError("a letter is outside the target alphabet")
        for reading in self.readings:
            variable = self.variable(reading.variable)
            if len(reading.assignment.images) != variable.size:
                raise ValueError("a reading must assign every source letter")
            if sorted(reading.wanted) != list(range(reading.assignment.degree)):
                raise ValueError("a prescribed image must be a permutation of the reading set")

    def variable(self, index):
        if not 0 <= index < len(self.variables):
            raise ValueError("unknown variable number")
        return self.variables[index]


@dataclass(frozen=True)
class Test:
    comparison: int
    assignment: Assignment


@dataclass(frozen=True)
class Witness:
    words: tuple[Word, ...]


@dataclass(frozen=True)
class Obstruction:
    tests: tuple[Test, ...]


def reduce_word(word):
    stack = []
    for letter in word:
        if stack and stack[-1] == letter:
            stack.pop()
        else:
            stack.append(letter)
    return tuple(stack)


def image_word(word, letters):
    return reduce_word(letters[x] for x in word)


def compose(a, b):
    return tuple(a[i] for i in b)


def inverse(p):
    result = [0] * len(p)
    for i, j in enumerate(p):
        result[j] = i
    return tuple(result)


def evaluate(word, assignment):
    value = tuple(range(assignment.degree))
    for index, letter in enumerate(word):
        p = assignment.images[letter]
        value = compose(value, inverse(p) if index % 2 else p)
    return value


def check_witness(diagram, certificate):
    """Verify the ordinary words by direct substitutions and readings."""
    if len(certificate.words) != len(diagram.variables):
        return False
    for word, variable in zip(certificate.words, diagram.variables):
        if len(word) % 2 != variable.parity or any(not 0 <= x < variable.size for x in word):
            return False
    for comparison in diagram.comparisons:
        values = []
        for side in (comparison.left, comparison.right):
            if isinstance(side, Image):
                values.append(image_word(certificate.words[side.variable], side.letters))
            else:
                values.append(reduce_word(side))
        if values[0] != values[1]:
            return False
    return all(evaluate(certificate.words[r.variable], r.assignment) == r.wanted
               for r in diagram.readings)


@dataclass(frozen=True)
class Field:
    variable: int
    index: int


@dataclass(frozen=True)
class Row:
    value: tuple
    fields: tuple


def key(row, field):
    return row.fields[field.index]


def update(left, right, domains):
    """Enforce support for one equality. Return False for a contradiction."""
    if not isinstance(left, Field):
        if not isinstance(right, Field):
            return left == right
        left, right = right, left
    i = left.variable
    if not isinstance(right, Field):
        domains[i] = [row for row in domains[i] if key(row, left) == right]
        return bool(domains[i])
    j = right.variable
    if i == j:
        domains[i] = [row for row in domains[i] if key(row, left) == key(row, right)]
        return bool(domains[i])
    common = {key(row, left) for row in domains[i]} & {key(row, right) for row in domains[j]}
    if not common:
        return False
    domains[i] = [row for row in domains[i] if key(row, left) in common]
    domains[j] = [row for row in domains[j] if key(row, right) in common]
    return True


def solutions(domains, equalities):
    """Generator of work ticks. Its return value is a satisfying tuple or None."""
    pending = [domains]
    while pending:
        domains = pending.pop()
        if any(not domain for domain in domains):
            continue
        while True:
            sizes = tuple(map(len, domains))
            for left, right in equalities:
                yield None
                if not update(left, right, domains):
                    break
            else:
                if sizes != tuple(map(len, domains)):
                    continue
                undecided = [i for i, domain in enumerate(domains) if len(domain) > 1]
                if not undecided:
                    return tuple(domain[0].value for domain in domains)
                i = min(undecided, key=lambda j: len(domains[j]))
                for row in reversed(domains[i]):
                    branch = domains.copy()
                    branch[i] = [row]
                    pending.append(branch)
                    yield None
            break
    return None


def field_for(variables, i, recipe):
    fields = variables[i]
    if recipe not in fields:
        fields[recipe] = len(fields)
    return Field(i, fields[recipe])


def spellings(size, parity, bound):
    for n in range(parity, bound + 1, 2):
        for word in product(range(size), repeat=n):
            if all(a != b for a, b in zip(word, word[1:])):
                yield word


def positive_search(diagram):
    projections = [{} for _ in diagram.variables]
    equalities = []
    for comparison in diagram.comparisons:
        sides = []
        for side in (comparison.left, comparison.right):
            if isinstance(side, Image):
                sides.append(field_for(projections, side.variable, side.letters))
            else:
                sides.append(reduce_word(side))
        equalities.append(tuple(sides))
    readings = [[] for _ in diagram.variables]
    for reading in diagram.readings:
        readings[reading.variable].append(reading)
    for bound in count():
        domains = []
        for variable, maps, tests in zip(diagram.variables, projections, readings):
            rows = []
            for word in spellings(variable.size, variable.parity, bound):
                yield None
                if all(evaluate(word, r.assignment) == r.wanted for r in tests):
                    fields = tuple(image_word(word, letters) for letters in maps)
                    rows.append(Row(word, fields))
            domains.append(rows)
        values = yield from solutions(domains, equalities)
        if values is not None:
            yield Witness(values)
        yield None


def finite_plan(diagram, tests):
    """Build product factors for each source and equality coordinates."""
    by_comparison = [[] for _ in diagram.comparisons]
    for test in tests:
        if not 0 <= test.comparison < len(diagram.comparisons):
            raise ValueError("test names an unknown comparison")
        size = diagram.comparisons[test.comparison].target_size
        if len(test.assignment.images) != size:
            raise ValueError("test must assign every target letter")
        by_comparison[test.comparison].append(test.assignment)

    factors = [{} for _ in diagram.variables]
    recipes = [{} for _ in diagram.variables]
    wanted = [[] for _ in diagram.variables]
    equalities = []
    for reading in diagram.readings:
        field = field_for(factors, reading.variable, reading.assignment)
        wanted[reading.variable].append((field.index, reading.wanted))
    for comparison, assignments in zip(diagram.comparisons, by_comparison):
        sides = []
        for side in (comparison.left, comparison.right):
            if isinstance(side, Image):
                i = side.variable
                positions = []
                for assignment in assignments:
                    pulled_back = Assignment(assignment.degree, tuple(assignment.images[x] for x in side.letters))
                    positions.append(field_for(factors, i, pulled_back).index)
                sides.append(field_for(recipes, i, tuple(positions)))
            else:
                sides.append((len(side) % 2,) + tuple(evaluate(side, a) for a in assignments))
        equalities.append(tuple(sides))
    return factors, recipes, wanted, equalities


def multiply(a, b):
    return tuple(compose(p, q) for p, q in zip(a, b))


def identity(factors):
    return tuple(tuple(range(a.degree)) for a in factors)


def letter_values(variable, factors):
    return tuple(tuple(f.images[x] for f in factors) for x in range(variable.size))


def finite_row(state, parity, recipes, wanted):
    if all(state[i] == value for i, value in wanted):
        return Row(state, tuple((parity,) + tuple(state[i] for i in indices) for indices in recipes))
    return None


def finite_domain(variable, factors, recipes, wanted):
    """Enumerate the image by single-letter moves with an explicit parity bit."""
    generators = letter_values(variable, factors)
    inverses = tuple(tuple(inverse(p) for p in g) for g in generators)
    zeros = (0, identity(factors))
    seen = {zeros}
    pending = deque([zeros])
    domain = []
    while pending:
        parity, state = pending.popleft()
        if parity == variable.parity:
            row = finite_row(state, parity, recipes, wanted)
            if row is not None:
                domain.append(row)
        for letter in inverses if parity else generators:
            yield None
            step = (1 - parity, multiply(state, letter))
            if step not in seen:
                seen.add(step)
                pending.append(step)
    return domain


def obstructs(diagram, tests):
    factors, recipes, wanted, equalities = finite_plan(diagram, tests)
    domains = []
    for v, f, r, w in zip(diagram.variables, factors, recipes, wanted):
        domains.append((yield from finite_domain(v, f, r, w)))
        yield None
    return (yield from solutions(domains, equalities)) is None


def negative_search(diagram, early_tests):
    tests = tuple(early_tests)
    if (yield from obstructs(diagram, tests)):
        yield Obstruction(tests)
    for degree in count(2):
        group = []
        for p in permutations(range(degree)):
            group.append(p)
            yield None
        tests = list(early_tests)
        for index, comparison in enumerate(diagram.comparisons):
            for images in product(group, repeat=comparison.target_size):
                # A constant assignment depends only on the alternating parity,
                # already known in every finite domain.
                if images and any(p != images[0] for p in images[1:]):
                    tests.append(Test(index, Assignment(degree, images)))
                yield None
        tests = tuple(tests)
        if (yield from obstructs(diagram, tests)):
            yield Obstruction(tests)


def solve(diagram, *, early_tests=()):
    """Return a Witness or Obstruction. Optional extra tests only change search order."""
    searches = positive_search(diagram), negative_search(diagram, tuple(early_tests))
    while True:
        for search in searches:
            result = next(search)
            if result is not None:
                return result


def independent_domain(variable, factors, recipes, wanted):
    """Alternate construction using the even subgroup's generators x o^-1."""
    unit = identity(factors)
    if variable.size == 0:
        row = finite_row(unit, 0, recipes, wanted) if variable.parity == 0 else None
        return [row] if row is not None else []
    letters = letter_values(variable, factors)
    origin = letters[0]
    origin_inverse = tuple(inverse(p) for p in origin)
    generators = tuple(multiply(x, origin_inverse) for x in letters[1:])
    subgroup = {unit}
    layer = {unit}
    while layer:
        layer = {multiply(s, g) for s in layer for g in generators} - subgroup
        subgroup.update(layer)
    domain = []
    for state in subgroup:
        if variable.parity:
            state = multiply(state, origin)
        row = finite_row(state, variable.parity, recipes, wanted)
        if row is not None:
            domain.append(row)
    return domain


def check_obstruction(diagram, certificate):
    """Verify a finite impossibility certificate without either dovetailed search.

    Compute the finite images using the even subgroup and its odd coset.
    Check the finite constraints by incremental enumeration, rather than by the
    solver's domain propagation. Every listed test is individually validated.
    """
    try:
        factors, recipes, wanted, equalities = finite_plan(diagram, certificate.tests)
    except ValueError:
        return False
    domains = [independent_domain(v, f, r, w)
               for v, f, r, w in zip(diagram.variables, factors, recipes, wanted)]
    if any(not domain for domain in domains):
        return True

    order = sorted(range(len(domains)), key=lambda i: len(domains[i]))
    stage = {i: j + 1 for j, i in enumerate(order)}
    checks = [[] for _ in range(len(domains) + 1)]
    for left, right in equalities:
        last = max((stage[f.variable] for f in (left, right) if isinstance(f, Field)), default=0)
        checks[last].append((left, right))

    def passes(level, rows):
        def value(side):
            return rows[side.variable].fields[side.index] if isinstance(side, Field) else side

        return all(value(left) == value(right) for left, right in checks[level])

    pending = [(0, {})]
    while pending:
        level, rows = pending.pop()
        if not passes(level, rows):
            continue
        if level == len(domains):
            return False
        i = order[level]
        pending.extend((level + 1, {**rows, i: row}) for row in domains[i])
    return True
