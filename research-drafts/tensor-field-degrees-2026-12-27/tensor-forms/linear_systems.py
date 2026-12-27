"""Finite subgroup, positive-support, and rank test for multiplier comparisons.

At a subgroup, label colors 0,...,b-1 with identity 0. Supply one
translation permutation for each color; translations[c][a] is c+a.
Each named coefficient is a sparse dict {(color, exponent_tuple): count}
of Laurent monomials with nonnegative integer multiplicities. A comparison
row is a sum of Terms, with a signed integer multiplier on each term.
The finite subgroup poset and each ambient subgroup's conjugacy partition
of its lower subgroups are supplied by the caller. All variables in
supports and in linear matrices are numbered starting from zero.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import product

import sympy as sp
from sympy.polys.matrices import DomainMatrix


@dataclass(frozen=True)
class Term:
    variable: int
    coefficient: object
    sign: int = 1


@dataclass(frozen=True)
class SubgroupTable:
    subgroups: tuple
    conjugacy: tuple
    translations: tuple
    coefficients: dict


@dataclass(frozen=True)
class SupportWitness:
    subgroup: object
    supports: dict
    premise_rank: int
    extended_rank: int


@dataclass(frozen=True)
class Matrices:
    positive_rows: tuple
    colored_rows: tuple
    conclusion_rows: tuple
    colors: int


def _submasks(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset - 1) & mask


def _column_set(mask, size):
    return frozenset(i for i in range(size) if mask & (1 << i))


def _subtract_zeros(row):
    return {key: value for key, value in row.items() if value}


def _validate_translations(translations):
    size = len(translations)
    if not size or tuple(translations[0]) != tuple(range(size)):
        raise ValueError("the color table needs identity translation at color zero")
    for i, row in enumerate(translations):
        if len(row) != size or set(row) != set(range(size)) or row[0] != i:
            raise ValueError("each translation is a color permutation with its given value at zero")
    for i, row in enumerate(translations):
        for j, value in enumerate(row):
            if value != translations[j][i] or any(translations[value][k] != row[translations[j][k]]
                                                   for k in range(size)):
                raise ValueError("the supplied translations must describe a finite abelian group")


class LinearSystem:
    """Theorem li:algorithm using finite precomputed arithmetic data."""

    def __init__(self, *, columns, variables, identity, tables, premises, conclusion, positivity=None):
        if type(columns) is not int or columns < 0 or type(variables) is not int or variables < 0:
            raise ValueError("nonnegative unknown count and Laurent dimension required")
        self.columns, self.variables = columns, variables
        self.identity = identity
        self.tables = dict(tables)
        self.premises = tuple(tuple(row) for row in premises)
        self.conclusion = tuple(conclusion)
        self._positivity = positivity
        self._positive_cache = {}
        self._rank_cache = {}
        self._lower = {h: frozenset(table.subgroups) for h, table in self.tables.items()}
        if self._lower.get(identity) != frozenset({identity}):
            raise ValueError("the identity subgroup must occur with no proper subgroups")
        if not any(lower == self.tables.keys() for lower in self._lower.values()):
            raise ValueError("a full ambient subgroup table is required")
        row_names = set()
        for row in (*self.premises, self.conclusion):
            for term in row:
                if (not isinstance(term, Term) or type(term.variable) is not int
                        or not 0 <= term.variable < columns or type(term.sign) is not int):
                    raise ValueError("comparison terms require a valid variable and an integer multiplier")
                row_names.add(term.coefficient)
        self._classes = {}
        for h, table in self.tables.items():
            lower = self._lower[h]
            if not {h, identity} <= lower or lower - self.tables.keys():
                raise ValueError("each table needs the complete lower subgroup list")
            if any(self._lower[j] - lower or (j != h and h in self._lower[j]) for j in lower):
                raise ValueError("subgroup inclusions must be transitive and antisymmetric")
            parts = tuple(tuple(c) for c in table.conjugacy)
            memberships = [j for part in parts for j in part]
            if (set(memberships) != lower or len(memberships) != len(lower) or any(not c for c in parts)
                    or (identity,) not in parts or (h,) not in parts):
                raise ValueError("conjugacy classes must partition the lower subgroups of their ambient subgroup")
            if any(len({len(self._lower[j]) for j in c}) != 1 for c in parts):
                raise ValueError("conjugate subgroups must have equal lower interval sizes")
            self._classes[h] = tuple(sorted(parts, key=lambda c: len(self._lower[c[0]])))
            _validate_translations(table.translations)
            if row_names - table.coefficients.keys():
                raise ValueError("each subgroup needs all coefficients, including zero tables")
            for coefficient in table.coefficients.values():
                for (color, exponent), multiplicity in coefficient.items():
                    if (type(color) is not int or not 0 <= color < len(table.translations)
                            or not isinstance(exponent, tuple) or len(exponent) != variables
                            or any(type(p) is not int for p in exponent)
                            or type(multiplicity) is not int or multiplicity < 0):
                        raise ValueError("invalid color index, Laurent exponent tuple, or coefficient multiplicity")
        self._matrices = {h: self._build(table) for h, table in self.tables.items()}
        self._field = sp.QQ.frac_field(*sp.symbols(f"p0:{variables}")) if variables else sp.QQ
        self._monomials = {}

    @staticmethod
    def _collect(row, coefficients):
        collected = Counter()
        for term in row:
            for (color, p), count in coefficients[term.coefficient].items():
                collected[term.variable, color, p] += term.sign * count
        return _subtract_zeros(collected)

    def _build(self, table):
        size = len(table.translations)
        positive = []
        expanded = []

        def expansion(row):
            output = [Counter() for _ in range(size)]
            for (variable, color, p), coefficient in row.items():
                for a, b in enumerate(table.translations[color]):
                    output[b][variable * size + a, p] += coefficient
            return tuple(_subtract_zeros(r) for r in output)

        for row in self.premises:
            row = self._collect(row, table.coefficients)
            augmented = Counter()
            for (variable, _, p), coefficient in row.items():
                augmented[variable, p] += coefficient
            positive.append(_subtract_zeros(augmented))
            expanded.extend(expansion(row))
        return Matrices(tuple(positive), tuple(expanded), expansion(self._collect(self.conclusion, table.coefficients)), size)

    def matrices(self, subgroup):
        """Return augmented and color-expanded sparse rows at a subgroup."""
        return self._matrices[subgroup]

    def _support_mask(self, support):
        mask = 0
        for i in support:
            if type(i) is not int or not 0 <= i < self.columns:
                raise ValueError("the support contains an invalid variable")
            mask |= 1 << i
        return mask

    def _positive(self, subgroup, mask):
        key = subgroup, mask
        if key not in self._positive_cache:
            active = sorted(_column_set(mask, self.columns))
            positions = {i: j for j, i in enumerate(active)}
            rows = tuple({(positions[i], p): c for (i, p), c in row.items() if i in positions}
                         for row in self._matrices[subgroup].positive_rows)
            if not active or not any(rows):
                answer = True
            else:
                solver = self._positivity
                if solver is None:
                    from positive_laurent import positive_kernel
                    solver = positive_kernel
                answer = solver(rows, len(active), self.variables)
            self._positive_cache[key] = answer
        return self._positive_cache[key]

    def positive_support(self, subgroup, support):
        """Does the augmented matrix have a positive solution of exactly this support?"""
        return self._positive(subgroup, self._support_mask(support))

    def _monomial(self, exponent):
        if exponent not in self._monomials:
            result = self._field.one
            if self.variables:
                for variable, power in zip(self._field.gens, exponent):
                    if power:
                        result *= variable**power
            self._monomials[exponent] = result
        return self._monomials[exponent]

    def _ranks(self, subgroup, mask):
        key = subgroup, mask
        if key not in self._rank_cache:
            table = self._matrices[subgroup]
            active = sorted(_column_set(mask, self.columns))
            positions = {v * table.colors + c: i for i, (v, c) in
                         enumerate(product(active, range(table.colors)))}

            def rank(rows):
                entries = {}
                for i, row in enumerate(rows):
                    values = {}
                    for (column, p), c in row.items():
                        if column in positions:
                            j = positions[column]
                            values[j] = values.get(j, self._field.zero) + c * self._monomial(p)
                    if values:
                        entries[i] = _subtract_zeros(values)
                if not positions or not entries:
                    return 0
                return DomainMatrix(entries, (len(rows), len(positions)), self._field).rank()

            self._rank_cache[key] = rank(table.colored_rows), rank(table.colored_rows + table.conclusion_rows)
        return self._rank_cache[key]

    def ranks(self, subgroup, support):
        """Premise and extended rank on all colors of the indicated variables."""
        return self._ranks(subgroup, self._support_mask(support))

    def _feasible_masks(self, orbit, masks, full):
        if orbit == (self.identity,):
            options = (full,)
        else:
            available = full
            for j in orbit:
                for k in self._lower[j] - {j}:
                    available &= masks[k]
            options = _submasks(available)
        for mask in options:
            if all(self._positive(j, mask) for j in orbit):
                yield mask

    def greatest_supports(self, subgroup):
        """Return the greatest feasible support profile below subgroup, or None."""
        classes = self._classes[subgroup]
        full = (1 << self.columns) - 1
        if not self._positive(self.identity, full):
            return None
        masks = {}
        for orbit in classes:
            # Adding positive solutions takes the union of their supports.
            # Submasks visit supersets first, so the first feasible mask
            # contains every feasible mask in this lower-support bound.
            mask = next(self._feasible_masks(orbit, masks, full))
            masks.update(dict.fromkeys(orbit, mask))
        return {j: _column_set(mask, self.columns) for j, mask in masks.items()}

    def witnesses(self):
        """Enumerate every support profile witnessing failure of implication."""
        full = (1 << self.columns) - 1
        if not self._positive(self.identity, full):
            return
        for h, classes in self._classes.items():
            masks = {}

            # Traverse depth first, assigning a whole conjugacy class together.
            stack = [self._feasible_masks(classes[0], masks, full)]
            while stack:
                level = len(stack) - 1
                orbit = classes[level]
                mask = next(stack[-1], None)
                if mask is None:
                    stack.pop()
                    for j in orbit:
                        masks.pop(j, None)
                    continue
                masks.update(dict.fromkeys(orbit, mask))
                if level + 1 < len(classes):
                    stack.append(self._feasible_masks(classes[level + 1], masks, full))
                    continue
                before, after = self._ranks(h, masks[h])
                if before < after:
                    supports = {j: _column_set(m, self.columns) for j, m in masks.items()}
                    yield SupportWitness(h, supports, before, after)

    def counterexample(self):
        """Check one greatest profile per subgroup and return a witness if any."""
        for h in self.tables:
            supports = self.greatest_supports(h)
            if supports is None:
                return None
            # Extending a smaller kernel witness by zeros preserves both
            # the premise equations and its nonzero conclusion.
            before, after = self.ranks(h, supports[h])
            if before < after:
                return SupportWitness(h, supports, before, after)
        return None
