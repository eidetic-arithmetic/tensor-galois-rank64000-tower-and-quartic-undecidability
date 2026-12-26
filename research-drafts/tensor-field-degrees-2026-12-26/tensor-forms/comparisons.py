"""Exact multiplication tensors for arbitrary bilinear products.

Pass build_algebra an n by n by n table with product[i][j][l] the
coefficient of basis vector l in basis vector i times basis vector j.
Use exact SymPy scalars. Maps act on column coordinates. TensorComparison
stores the output map, so the map on the third (dual) slot is its inverse
transpose. TensorComparison.site_maps() returns all three site maps. The
sparse tensor uses the order (left, right, output).
"""

from dataclasses import dataclass

import sympy as sp


VERTICES = ("0", "1", "2", "a1", "b1", "a2", "b2")
MAIN_ARROWS = (("0", "1"), ("1", "2"))
TERMINALS = (("1", "a1"), ("1", "b1"), ("2", "a2"), ("2", "b2"))
TERMINAL_SIZES = (1, 2, 1, 2)


def _expanded(matrix):
    return sp.ImmutableMatrix(matrix.applyfunc(sp.expand))


def _matrix(matrix, rows, columns, name):
    result = sp.ImmutableMatrix(matrix)
    if result.shape != (rows, columns):
        raise ValueError(f"{name} must have shape {(rows, columns)}")
    if result.has(sp.Float):
        raise ValueError(f"{name} requires exact scalars")
    return _expanded(result)


def _place(matrix, rows, columns, block):
    for i, row in enumerate(rows):
        for j, column in enumerate(columns):
            matrix[row, column] = block[i, j]


class ComparisonAlgebra:
    """The associative algebra A(B), with vertex, arrow, and path indices."""

    def __init__(self, product):
        table = tuple(tuple(tuple(map(sp.sympify, entry)) for entry in row) for row in product)
        n = len(table)
        if any(len(row) != n or any(len(entry) != n for entry in row) for row in table):
            raise ValueError("product must be an n by n by n structure-constant table")
        if any(c.has(sp.Float) for row in table for entry in row for c in entry):
            raise ValueError("product requires exact scalars")
        self.product = table
        self.n = n
        self.vertices = {name: i for i, name in enumerate(VERTICES)}
        next_index = len(self.vertices)

        def indices(size):
            nonlocal next_index
            block = tuple(range(next_index, next_index + size))
            next_index += size
            return block

        self.arrows = {edge: indices(n + 1) for edge in MAIN_ARROWS}
        self.arrows.update({edge: indices(size) for edge, size in zip(TERMINALS, TERMINAL_SIZES)})
        self.paths = {("0", "2"): indices(n + 1)}
        for i in (1, 2):
            self.paths[str(i - 1), f"a{i}"] = indices(n)
            self.paths[str(i - 1), f"b{i}"] = indices(2)
        self.dimension = next_index
        self.unit = sp.ImmutableMatrix([1] * len(self.vertices) + [0] * (next_index - len(self.vertices)))

        self.products = {(i, i): {i: sp.Integer(1)} for i in self.vertices.values()}
        for (source, target), block in {**self.arrows, **self.paths}.items():
            for i in block:
                self.products[self.vertices[source], i] = {i: sp.Integer(1)}
                self.products[i, self.vertices[target]] = {i: sp.Integer(1)}

        first, second = (self.arrows[edge] for edge in MAIN_ARROWS)
        output = self.paths["0", "2"]
        for i, left in enumerate(first):
            for j, right in enumerate(second):
                if i == 0 or j == 0:
                    self.products[left, right] = {output[i + j]: sp.Integer(1)}
                else:
                    coefficients = {output[k + 1]: c for k, c in enumerate(table[i - 1][j - 1]) if c != 0}
                    if coefficients:
                        self.products[left, right] = coefficients

        for i in (1, 2):
            source, middle = str(i - 1), str(i)
            arrow = self.arrows[source, middle]
            a = f"a{i}"
            b = f"b{i}"
            for left, result in zip(arrow[1:], self.paths[source, a]):
                self.products[left, self.arrows[middle, a][0]] = {result: sp.Integer(1)}
            for right, result in zip(self.arrows[middle, b], self.paths[source, b]):
                self.products[arrow[0], right] = {result: sp.Integer(1)}

    def sparse_tensor(self):
        """Return the nonzero coefficients indexed by (left, right, dual slot)."""
        return {(i, j, l): c for (i, j), output in self.products.items() for l, c in output.items()}

    def basis_vector(self, index):
        return sp.ImmutableMatrix(self.dimension, 1, lambda i, _: int(i == index))

    def multiply(self, left, right):
        left = _matrix(left, self.dimension, 1, "left element")
        right = _matrix(right, self.dimension, 1, "right element")
        result = sp.zeros(self.dimension, 1)
        for (i, j), output in self.products.items():
            scalar = left[i] * right[j]
            if scalar != 0:
                for l, coefficient in output.items():
                    result[l] += scalar * coefficient
        return _expanded(result)

    def _left_matrix(self, element):
        matrix = sp.zeros(self.dimension)
        for (i, j), output in self.products.items():
            if element[i] != 0:
                for l, coefficient in output.items():
                    matrix[l, j] += element[i] * coefficient
        return _expanded(matrix)

    def _right_matrix(self, element):
        matrix = sp.zeros(self.dimension)
        for (i, j), output in self.products.items():
            if element[j] != 0:
                for l, coefficient in output.items():
                    matrix[l, i] += element[j] * coefficient
        return _expanded(matrix)

    def unit_inverse(self, element):
        """Invert an element, rejecting a zero vertex component."""
        element = _matrix(element, self.dimension, 1, "unit")
        diagonal_inverse = sp.zeros(self.dimension, 1)
        for i in self.vertices.values():
            if element[i] == 0:
                raise ValueError("unit has a zero vertex component")
            diagonal_inverse[i] = 1 / element[i]
        radical = self.multiply(diagonal_inverse, element) - self.unit
        return self.multiply(self.unit - radical + self.multiply(radical, radical), diagonal_inverse)

    def _conjugation(self, element):
        return _expanded(self._left_matrix(element) * self._right_matrix(self.unit_inverse(element)))


def build_algebra(product):
    """Build A(B) and its sparse multiplication tensor from the bilinear table."""
    return ComparisonAlgebra(product)


@dataclass(frozen=True)
class TensorComparison:
    left: sp.ImmutableMatrix
    right: sp.ImmutableMatrix
    output: sp.ImmutableMatrix

    @classmethod
    def from_sites(cls, left, right, dual):
        """Make a comparison from the two inputs and the actual dual-site map."""
        return cls(_expanded(sp.ImmutableMatrix(left)), _expanded(sp.ImmutableMatrix(right)),
                   _expanded(sp.ImmutableMatrix(dual).inv().T))

    def site_maps(self):
        """Return the maps on the two inputs and the output dual."""
        return self.left, self.right, _expanded(self.output.inv().T)

    def then(self, following):
        """Compose self followed by following, with the same order in each slot."""
        return TensorComparison(
            _expanded(following.left * self.left),
            _expanded(following.right * self.right),
            _expanded(following.output * self.output),
        )


@dataclass(frozen=True)
class AlgebraWitness:
    base_map: sp.ImmutableMatrix
    conjugator: sp.ImmutableMatrix
    scales: tuple
    terminal_maps: tuple


@dataclass(frozen=True)
class ComparisonWitness:
    algebra_map: sp.ImmutableMatrix
    algebra: AlgebraWitness
    output_unit: sp.ImmutableMatrix
    right_unit: sp.ImmutableMatrix


def _check_same_dimension(source, target):
    if source.dimension != target.dimension:
        raise ValueError("the two algebras have different dimensions")


def _check_base_map(source, target, base_map):
    if sp.expand(base_map.det()) == 0:
        raise ValueError("base map is singular")
    n = source.n
    for i in range(n):
        for j in range(n):
            left = base_map * sp.ImmutableMatrix(source.product[i][j])
            right = sp.zeros(n, 1)
            for p in range(n):
                for q in range(n):
                    scalar = base_map[p, i] * base_map[q, j]
                    if scalar != 0:
                        right += scalar * sp.ImmutableMatrix(target.product[p][q])
            if _expanded(left - right) != sp.zeros(n, 1):
                raise ValueError("base map does not preserve the bilinear product")


def lift_isomorphism(source, target, base_map, *, conjugator=None, scales=(1, 1), terminal_maps=None):
    """Lift a bilinear isomorphism using the specified target vertex and arrow changes."""
    _check_same_dimension(source, target)
    base_map = _matrix(base_map, source.n, source.n, "base map")
    _check_base_map(source, target, base_map)
    scales = tuple(map(sp.sympify, scales))
    if len(scales) != 2 or any(scale == 0 or scale.has(sp.Float) for scale in scales):
        raise ValueError("two nonzero exact arrow scales are required")
    if terminal_maps is None:
        terminal_maps = tuple(sp.eye(size) for size in TERMINAL_SIZES)
    terminal_maps = tuple(terminal_maps)
    if len(terminal_maps) != len(TERMINALS):
        raise ValueError("four terminal maps in the order a1, b1, a2, b2 are required")
    terminal_maps = tuple(_matrix(mat, size, size, "terminal map")
                          for mat, size in zip(terminal_maps, TERMINAL_SIZES))
    if any(sp.expand(mat.det()) == 0 for mat in terminal_maps):
        raise ValueError("terminal maps must be invertible")

    result = sp.eye(source.dimension)
    extended = sp.diag(sp.Integer(1), base_map)
    for edge, scale in zip(MAIN_ARROWS, scales):
        _place(result, target.arrows[edge], source.arrows[edge], scale * extended)
    for edge, terminal_map in zip(TERMINALS, terminal_maps):
        _place(result, target.arrows[edge], source.arrows[edge], terminal_map)
    _place(result, target.paths["0", "2"], source.paths["0", "2"], scales[0] * scales[1] * extended)
    for i, (scale, a_map, b_map) in enumerate(zip(scales, terminal_maps[::2], terminal_maps[1::2]), 1):
        a_path = str(i - 1), f"a{i}"
        b_path = str(i - 1), f"b{i}"
        _place(result, target.paths[a_path], source.paths[a_path], scale * a_map[0, 0] * base_map)
        _place(result, target.paths[b_path], source.paths[b_path], scale * b_map)

    if conjugator is not None:
        conjugator = _matrix(conjugator, target.dimension, 1, "vertex conjugator")
        if any(conjugator[i] != 1 for i in target.vertices.values()):
            raise ValueError("vertex conjugator must lie in 1 plus the radical")
        result = target._conjugation(conjugator) * result
    return _expanded(result)


def extract_isomorphism(source, target, algebra_map):
    """Recover the bilinear isomorphism and all extra choices from an algebra isomorphism."""
    _check_same_dimension(source, target)
    algebra_map = _matrix(algebra_map, target.dimension, source.dimension, "algebra map")
    conjugator = sp.zeros(target.dimension, 1)
    for name, index in source.vertices.items():
        image = algebra_map[:, index]
        conjugator += target.multiply(image, target.basis_vector(target.vertices[name]))
    if any(conjugator[i] != 1 for i in target.vertices.values()):
        raise ValueError("algebra map does not preserve the named vertices modulo the radical")
    vertex_fixed = _expanded(target._conjugation(target.unit_inverse(conjugator)) * algebra_map)
    scales = tuple(vertex_fixed[target.arrows[edge][0], source.arrows[edge][0]] for edge in MAIN_ARROWS)
    if any(scale == 0 for scale in scales):
        raise ValueError("algebra map has a zero main-arrow scale")
    first = MAIN_ARROWS[0]
    base_map = _expanded(vertex_fixed.extract(target.arrows[first][1:], source.arrows[first][1:]) / scales[0])
    terminal_maps = tuple(vertex_fixed.extract(target.arrows[edge], source.arrows[edge]) for edge in TERMINALS)
    reconstructed = lift_isomorphism(source, target, base_map, conjugator=conjugator,
                                     scales=scales, terminal_maps=terminal_maps)
    if reconstructed != algebra_map:
        raise ValueError("algebra map does not preserve the associative product")
    return AlgebraWitness(base_map, _expanded(conjugator), scales, terminal_maps)


def lift_comparison(source, target, base_map, *, output_unit=None, right_unit=None,
                    conjugator=None, scales=(1, 1), terminal_maps=None):
    """Lift a bilinear isomorphism to three independent changes of basis."""
    algebra_map = lift_isomorphism(source, target, base_map, conjugator=conjugator,
                                  scales=scales, terminal_maps=terminal_maps)
    output_unit = _matrix(target.unit if output_unit is None else output_unit,
                          target.dimension, 1, "output unit")
    right_unit = _matrix(target.unit if right_unit is None else right_unit,
                         target.dimension, 1, "right unit")
    target.unit_inverse(output_unit)
    output = _expanded(target._left_matrix(output_unit) * algebra_map)
    left = _expanded(target._right_matrix(target.unit_inverse(right_unit)) * output)
    right = _expanded(target._left_matrix(right_unit) * algebra_map)
    return TensorComparison(left, right, output)


def extract_comparison(source, target, comparison):
    """Recover the original bilinear isomorphism from any valid tensor comparison."""
    _check_same_dimension(source, target)
    left, right, output = (_matrix(mat, target.dimension, source.dimension, name)
                           for mat, name in ((comparison.left, "left map"),
                                             (comparison.right, "right map"),
                                             (comparison.output, "output map")))
    output_unit = _expanded(output * source.unit)
    right_unit = _expanded(right * source.unit)
    algebra_map = _expanded(target._left_matrix(target.unit_inverse(output_unit)) * output)
    algebra = extract_isomorphism(source, target, algebra_map)
    if left != _expanded(target._right_matrix(target.unit_inverse(right_unit)) * output):
        raise ValueError("left map is inconsistent with the tensor comparison")
    if right != _expanded(target._left_matrix(right_unit) * algebra_map):
        raise ValueError("right map is inconsistent with the tensor comparison")
    return ComparisonWitness(algebra_map, algebra, output_unit, right_unit)
