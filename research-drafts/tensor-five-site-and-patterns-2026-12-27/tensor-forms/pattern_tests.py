"""Sufficient tests on the letter maps of an exact pattern diagram.

Use assess(diagram) for the four independent tests or check(diagram, method)
for one. The result is an accepting trace, or None when that test does not
apply. Acceptance makes the pattern problem decidable by the corresponding
theorem. It does not assert solvability. These routines do not examine
vertices, endpoints, finite readings, or the spelling of prescribed paths.
The theorem applies when the specified readings are actual pattern maps.

Example:
    diagram = Diagram(
        (("red", "blue"), ("left", "right")),
        (Comparison(Reading(0, ("a", "b")), Reading(1, ("b", "a"))),),
    )
    assert check(diagram, "ternary") is not None

Number source variables from zero. Reading.images gives each image in the
order of its source alphabet. Equal target labels identify letters within
that comparison. A prescribed path is opaque. Alphabets and images may
use arbitrary hashable labels. Use synchronized_blocks to inspect the full
common palette before a block with a prescription is treated as constant.

Methods:
    ternary       Word-Marginals §66, rank at most three.
    pair_descent  Word-Marginals §64 with the §66 terminal case.
    pairs_legacy  The original §64 recursion down to rank zero.
    distinct_joins Word-Marginals §75.
    cuts          Tensor-Matchings §§10–11, with both kinds of cuts.

The searches try all inequivalent choices as needed and return one witness.
The numbers in a trace refer to the current diagram, whose variables are
renumbered after each reduction. Search size can grow quickly with many
incomparable partitions or occurrences having multiple eligible sides.
"""

from dataclasses import dataclass
from functools import cache
from itertools import combinations, product
from typing import Hashable


@dataclass(frozen=True)
class Reading:
    variable: int
    images: tuple[Hashable, ...]


@dataclass(frozen=True)
class Comparison:
    left: Reading
    right: Reading


@dataclass(frozen=True)
class Prescription:
    reading: Reading
    path: object = None


@dataclass(frozen=True)
class Diagram:
    alphabets: tuple[tuple[Hashable, ...], ...]
    equations: tuple[Comparison | Prescription, ...]


@dataclass(frozen=True)
class Trace:
    rule: str
    rank: int
    detail: tuple = ()
    next: "Trace | None" = None


Partition = tuple[int, ...]
Symbol = tuple[int, Partition]
Occurrence = tuple[int, tuple[int, ...]]
Equation = tuple[Occurrence, ...]


@dataclass(frozen=True)
class Block:
    """One component of split variables, including its complete alphabet."""

    symbols: tuple[Symbol, ...]
    letters: tuple[tuple[int, ...], ...]
    prescribed: bool

    @property
    def constant(self):
        return self.prescribed or not self.letters

    def projection(self, symbol):
        i = self.symbols.index(symbol)
        return tuple(letter[i] for letter in self.letters)


@dataclass(frozen=True)
class State:
    sizes: tuple[int, ...]
    equations: tuple[Equation, ...]

    @property
    def rank(self):
        return max((len(set(images)) for eq in self.equations for _, images in eq), default=0)


def partition(values):
    classes = {}
    return tuple(classes.setdefault(value, len(classes)) for value in values)


def arity(p):
    return len(set(p))


@cache
def refines(p, q):
    return partition(zip(p, q)) == p


@cache
def join(p, q):
    parents = list(range(len(p)))

    def root(i):
        while parents[i] != i:
            parents[i] = parents[parents[i]]
            i = parents[i]
        return i

    for grouping in (p, q):
        first = {}
        for i, value in enumerate(grouping):
            j = first.setdefault(value, i)
            parents[root(i)] = root(j)
    return partition(root(i) for i in range(len(p)))


def meet(partitions):
    return partition(zip(*partitions))


def class_values(p, values):
    """Read a value on each p class, in canonical class order."""
    result = {}
    for c, value in zip(p, values):
        result.setdefault(c, value)
    return tuple(result[i] for i in range(len(result)))


def normalize(sizes, equations, *, drop_unused=True):
    # Keep separate occurrences, even when the equations happen to coincide.
    used = sorted({i for eq in equations for i, _ in eq}) if drop_unused else list(range(len(sizes)))
    names = {i: j for j, i in enumerate(used)}
    lines = []
    for eq in equations:
        target = {}
        line = []
        for i, images in eq:
            line.append((names[i], tuple(target.setdefault(a, len(target)) for a in images)))
        lines.append(tuple(line))
    return State(tuple(sizes[i] for i in used), tuple(lines))


def prepare(diagram, *, drop_unused=True):
    sizes = []
    for alphabet in diagram.alphabets:
        if not alphabet or len(set(alphabet)) != len(alphabet):
            raise ValueError("each source alphabet must be nonempty with distinct labels")
        sizes.append(len(alphabet))
    equations = []
    for eq in diagram.equations:
        if isinstance(eq, Comparison):
            parts = eq.left, eq.right
        elif isinstance(eq, Prescription):
            parts = (eq.reading,)
        else:
            raise TypeError("use Comparison or Prescription for each equation")
        line = []
        for reading in parts:
            if not 0 <= reading.variable < len(sizes):
                raise ValueError("reading names an unknown variable")
            if len(reading.images) != sizes[reading.variable]:
                raise ValueError("a reading must specify exactly one image per source letter")
            line.append((reading.variable, tuple(reading.images)))
        equations.append(tuple(line))
    return normalize(sizes, equations, drop_unused=drop_unused)


@cache
def source_partitions(state):
    result = [set() for _ in state.sizes]
    for eq in state.equations:
        for i, images in eq:
            result[i].add(partition(images))
    return tuple(tuple(sorted(p)) for p in result)


@cache
def maximal(parts):
    return tuple(p for p in parts if not any(q != p and refines(q, p) for q in parts))


@cache
def blocks(state):
    """Propagate a root letter through each block of injective comparisons."""
    adjacent = {(i, p): [] for i, parts in enumerate(source_partitions(state)) for p in parts}
    prescribed = set()
    for eq in state.equations:
        symbols = [(i, partition(img)) for i, img in eq]
        if len(eq) == 1:
            prescribed.add(symbols[0])
            continue
        (a, p), (b, q) = symbols
        left, right = (class_values(symbol[1], image) for symbol, (_, image) in zip(symbols, eq))
        forward = {i: right.index(label) for i, label in enumerate(left) if label in right}
        adjacent[a, p].append(((b, q), forward))
        adjacent[b, q].append(((a, p), {j: i for i, j in forward.items()}))

    unseen = set(adjacent)
    result = []
    while unseen:
        root = min(unseen)
        component = [root]
        unseen.remove(root)
        for vertex in component:
            for neighbor, _ in adjacent[vertex]:
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    component.append(neighbor)
        component = tuple(sorted(component))
        root = min(component, key=lambda v: (arity(v[1]), v))
        palette = []
        for letter in range(arity(root[1])):
            values = {root: letter}
            pending = [root]
            compatible = True
            for current in pending:
                for neighbor, mapping in adjacent[current]:
                    value = mapping.get(values[current])
                    if value is None or (neighbor in values and values[neighbor] != value):
                        compatible = False
                        break
                    if neighbor not in values:
                        values[neighbor] = value
                        pending.append(neighbor)
                if not compatible:
                    break
            if compatible:
                palette.append(tuple(values[v] for v in component))
        result.append(Block(component, tuple(sorted(palette)), bool(prescribed.intersection(component))))
    return tuple(result)


def synchronized_blocks(diagram):
    """Return block alphabets with source variable numbers as supplied."""
    return blocks(prepare(diagram, drop_unused=False))


def block_projections(state):
    sizes = []
    images = {}
    for block in blocks(state):
        for symbol in block.symbols:
            images[symbol] = None if block.constant else (len(sizes), block.projection(symbol))
        if not block.constant:
            sizes.append(len(block.letters))
    return sizes, images


def coarsened(images, i, p, q):
    entry = images[i, p]
    if entry is None:
        return None
    variable, letters = entry
    mapping = class_values(p, q)
    return variable, tuple(mapping[c] for c in letters)


def impose(equations, left, right):
    eq = tuple(x for x in (left, right) if x is not None)
    if eq:
        equations.append(eq)


@cache
def pair_descent(state, base):
    rank = state.rank
    if rank <= base:
        return Trace("rank", rank)
    all_parts = source_partitions(state)
    options = []
    pairs = []
    for i, parts in enumerate(all_parts):
        maxima = maximal(parts)
        count = {p: 0 for p in maxima}
        for p, q in combinations(maxima, 2):
            h = join(p, q)
            if arity(h) > 1:
                count[p] += 1
                count[q] += 1
                pairs.append((i, p, q, h))
        if max(count.values(), default=0) > 1:
            return None
        for q in parts:
            if q not in count:
                options.append(tuple((i, p, q) for p in maxima if refines(p, q)))
    sizes, images = block_projections(state)
    required = []
    for i, p, q, h in pairs:
        impose(required, coarsened(images, i, p, h), coarsened(images, i, q, h))
    for assignments in product(*options):
        equations = required.copy()
        for i, p, q in assignments:
            impose(equations, images[i, q], coarsened(images, i, p, q))
        child = normalize(sizes, equations)
        assert child.rank < rank
        witness = pair_descent(child, base)
        if witness is not None:
            return Trace("pair_descent", rank, (tuple(pairs), assignments), witness)
    return None


def distinct_joins(state):
    readings = {}
    count = 0
    for i, parts in enumerate(source_partitions(state)):
        joins = tuple(sorted({h for p, q in combinations(parts, 2) if arity(h := join(p, q)) > 1}))
        count += len(joins)
        for p in parts:
            qualifying = tuple(h for h in joins if refines(p, h))
            if any(arity(join(a, b)) != 1 for a, b in combinations(qualifying, 2)):
                return None
            readings[i, p] = tuple(class_values(p, h) for h in qualifying)
    for block in blocks(state):
        if not block.letters:
            continue
        parts = set()
        for symbol in block.symbols:
            letters = block.projection(symbol)
            parts.update(partition(reading[j] for j in letters) for reading in readings[symbol])
        if any(arity(join(a, b)) != 1 for a, b in combinations(sorted(parts), 2)):
            return None
    return Trace("distinct_joins", state.rank, (count,))


def cut_candidates(state, i, maxima):
    rank = state.rank
    newborn = len(state.sizes)
    for mask in range(1, (1 << len(maxima)) - 1, 2):
        groups = tuple(tuple(p for j, p in enumerate(maxima) if bool(mask & (1 << j)) == side)
                       for side in (True, False))
        left, right = groups
        kinds = []
        if all(arity(join(a, b)) == 1 for a, b in product(left, right)):
            kinds.append(("independent_cut", None))
        h = join(meet(left), meet(right))
        if arity(h) < rank and all(len(g) > 1 or arity(h) < arity(g[0]) for g in groups):
            kinds.append(("joint_cut", h))
        if not kinds:
            continue

        places = [(s, t, partition(images)) for s, eq in enumerate(state.equations)
                  for t, (v, images) in enumerate(eq) if v == i]
        choices = [tuple(k for k, group in enumerate(groups) if any(refines(p, q) for p in group))
                   for _, _, q in places]
        for assignment in product(*choices):
            equations = [list(eq) for eq in state.equations]
            for (s, t, _), side in zip(places, assignment):
                if side:
                    equations[s][t] = newborn, equations[s][t][1]
            lines = [tuple(eq) for eq in equations]
            for rule, new_partition in kinds:
                extended = lines if new_partition is None else lines + [((i, h), (newborn, h))]
                child = normalize(state.sizes + (state.sizes[i],), extended)
                detail = i, groups, new_partition, assignment
                yield child, rule, detail


@cache
def cuts(state):
    rank = state.rank
    if rank <= 3:
        return Trace("rank", rank)
    all_parts = source_partitions(state)
    maxima = [maximal(parts) for parts in all_parts]
    pivot = {}
    for i, maximal_parts in enumerate(maxima):
        if not any(arity(p) == rank for p in maximal_parts):
            continue
        if len(maximal_parts) == 1:
            pivot[i] = maximal_parts[0]
            continue

        # Cuts at different variables commute until the next rank reduction:
        # the choices here see only the letter maps of this variable.
        for child, rule, detail in cut_candidates(state, i, maximal_parts):
            witness = cuts(child)
            if witness is not None:
                return Trace(rule, rank, detail, witness)
        return None

    sizes, images = block_projections(state)
    equations = []
    for i, parts in enumerate(all_parts):
        if i in pivot:
            p = pivot[i]
            for q in parts:
                if q != p:
                    impose(equations, images[i, q], coarsened(images, i, p, q))
        else:
            retained = len(sizes)
            sizes.append(state.sizes[i])
            for q in parts:
                impose(equations, images[i, q], (retained, q))
    child = normalize(sizes, equations)
    assert child.rank < rank
    witness = cuts(child)
    return Trace("reduce_ready", rank, tuple(pivot.items()), witness) if witness is not None else None


def check(diagram, method="cuts"):
    """Return an accepting trace for one sufficient test, or None."""
    state = prepare(diagram)
    if method == "ternary":
        return Trace("rank", state.rank) if state.rank <= 3 else None
    if method == "pairs_legacy":
        return pair_descent(state, 0)
    if method == "pair_descent":
        return pair_descent(state, 3)
    if method == "distinct_joins":
        return distinct_joins(state)
    if method == "cuts":
        return cuts(state)
    raise ValueError("unknown letter-test method")


def assess(diagram):
    """Apply all four current tests independently."""
    methods = ("ternary", "pair_descent", "distinct_joins", "cuts")
    return {method: check(diagram, method) for method in methods}
