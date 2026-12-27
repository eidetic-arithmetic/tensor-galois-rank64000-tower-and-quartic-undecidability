"""Exact integral lattices of disjoint markings in small typed tensor shapes.

Rows are indexed by tensor basis words in lexicographic order (the last
slot varies fastest). A system maps each type to a matrix of generators
as columns, or to an iterable of generator vectors. Omitted types have
zero submodule. Returned lattice bases are in column Hermite normal form.
"""

from itertools import combinations
from math import prod
from operator import index

from sympy import Matrix, MatrixBase, ZZ, eye, kronecker_product, zeros
from sympy.matrices.normalforms import (
    hermite_normal_form,
    smith_normal_decomp,
    smith_normal_form,
)


def lattice_basis(generators):
    """Return the column Hermite basis of an integral matrix's image."""
    if any(entry.is_Integer is not True for entry in generators):
        raise ValueError("lattice generators must be integral")
    return hermite_normal_form(generators)


def lattice_contains(lattice, generators):
    """Test inclusion of the column lattices in the same ambient group."""
    return lattice_basis(lattice.row_join(generators)) == lattice_basis(lattice)


def smith_factors(lattice):
    """Return the positive, nonzero Smith factors of the column lattice."""
    if not lattice.rows or not lattice.cols:
        return ()
    diagonal = smith_normal_form(lattice, domain=ZZ)
    return tuple(abs(entry) for entry in diagonal.diagonal() if entry)


def integer_kernel(matrix):
    """Return a basis of the integral kernel, including zero-sized cases."""
    if not matrix.rows or not matrix.cols:
        return eye(matrix.cols)
    diagonal, _, change = smith_normal_decomp(matrix, domain=ZZ)
    rank = sum(entry != 0 for entry in diagonal.diagonal())
    return change[:, rank:]


def lattice_intersection(first, second):
    """Return the column Hermite basis of the intersection of two images."""
    relations = integer_kernel(first.row_join(-second))
    return lattice_basis(first * relations[:first.cols, :])


def _columns(rank, generators):
    if isinstance(generators, MatrixBase):
        matrix = generators
    else:
        vectors = [tuple(vector) for vector in generators]
        if any(len(vector) != rank for vector in vectors):
            raise ValueError("generator vector has the wrong number of coordinates")
        matrix = Matrix(len(vectors), rank, [entry for v in vectors for entry in v]).T
    if matrix.rows != rank:
        raise ValueError("generator matrix has the wrong number of rows")
    return lattice_basis(matrix)


class MarkingProblem:
    """A finite shape, integral slot submodules, and one demand per system."""

    def __init__(self, shape, ranks, systems, demands):
        self.shape = tuple(shape)
        self.ranks = {slot_type: index(rank) for slot_type, rank in ranks.items()}
        self.demands = tuple(index(demand) for demand in demands)
        systems = tuple(systems)
        if len(systems) != len(self.demands):
            raise ValueError("supply one demand for each system")
        if any(rank < 0 for rank in self.ranks.values()) or any(d < 0 for d in self.demands):
            raise ValueError("ranks and demands must be nonnegative")
        if set(self.shape) - self.ranks.keys() or any(
            system.keys() - self.ranks.keys() for system in systems
        ):
            raise ValueError("all slot types must have specified ranks")

        self.systems = tuple(
            {kind: _columns(rank, system.get(kind, ())) for kind, rank in self.ranks.items()}
            for system in systems
        )
        self.dimension = prod(self.ranks[kind] for kind in self.shape)
        self._whole_slots = tuple(eye(self.ranks[kind]) for kind in self.shape)

    def subsets(self):
        """Iterate over all nonempty sets of system indices."""
        indices = range(len(self.systems))
        for size in range(1, len(indices) + 1):
            yield from combinations(indices, size)

    def _sum_system(self, indices):
        choices = tuple(self.systems[i] for i in indices)
        return {
            kind: lattice_basis(Matrix.hstack(zeros(rank, 0), *(s[kind] for s in choices)))
            for kind, rank in self.ranks.items()
        }

    def _indices(self, subset):
        indices = tuple(sorted({index(i) for i in subset}))
        if any(i < 0 or i >= len(self.systems) for i in indices):
            raise ValueError("system index out of range")
        return indices

    def sum_system(self, subset):
        """Form the sum of the chosen systems at every type."""
        return self._sum_system(self._indices(subset))

    def sums_split(self):
        """Test whether each sum of systems is a direct summand at each type."""
        return all(
            all(factor == 1 for factor in smith_factors(lattice))
            for subset in self.subsets()
            for lattice in self._sum_system(subset).values()
        )

    def _marked_span(self, systems, demands):
        if not self.dimension or sum(demands) > len(self.shape):
            return zeros(self.dimension, 0)
        active = [
            (tuple(system[kind] for kind in self.shape), demand)
            for system, demand in zip(systems, demands)
            if demand
        ]

        def placements(i, slots, remaining):
            if i == len(active):
                yield kronecker_product(*slots) if slots else eye(1)
                return
            allowed, demand = active[i]
            for chosen in combinations((j for j in remaining if allowed[j].cols), demand):
                next_slots = slots.copy()
                for j in chosen:
                    next_slots[j] = allowed[j]
                yield from placements(i + 1, next_slots, remaining.difference(chosen))

        remaining = set(range(len(self.shape)))
        tensors = placements(0, list(self._whole_slots), remaining)
        generators = Matrix.hstack(zeros(self.dimension, 0), *tensors)
        return lattice_basis(generators)

    def product(self):
        """Span tensors with the required pairwise disjoint marked slots."""
        return self._marked_span(self.systems, self.demands)

    def cut(self, subset):
        """Span tensors meeting one subset's total demand in its sum system."""
        indices = self._indices(subset)
        demand = sum(self.demands[i] for i in indices)
        return self._marked_span((self._sum_system(indices),), (demand,))

    def marginals(self):
        """Intersect the subset cuts as integral lattices."""
        result = eye(self.dimension)
        for subset in self.subsets():
            if any(self.demands[i] for i in subset):
                result = lattice_intersection(result, self.cut(subset))
            if not result.cols:
                break
        return result
