"""Independent fixed-shape Hermite and Smith checks for insertion_basis."""

from itertools import combinations, product
from math import gcd
from random import Random

from sympy import Matrix, ZZ, zeros
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_decomp

from insertion_basis import InsertionBasis


def words(alphabets, shape):
    return tuple(product(*(alphabets[slot] for slot in shape)))


def vector(coefficients, word_list):
    return {(0, word): int(value) for word, value in zip(word_list, coefficients) if value}


def span(alphabets, shape, generators, copies=1):
    """Direct enumeration of all embeddings and all fillers in one shape."""
    letter_types = {letter: slot for slot, letters in alphabets.items() for letter in letters}
    target_words = words(alphabets, shape)
    indices = {(copy, word): j for j, (copy, word) in enumerate(product(range(copies), target_words))}
    columns = []
    for source in generators:
        nonzero = [(copy, word, value) for (copy, word), value in source.items() if value]
        if not nonzero:
            continue
        source_shape = tuple(letter_types[letter] for letter in nonzero[0][1])
        for slots in combinations(range(len(shape)), len(source_shape)):
            if tuple(shape[j] for j in slots) != source_shape:
                continue
            for target in target_words:
                # One representative of each possible filler on the unused slots.
                if any(target[j] != alphabets[shape[j]][0] for j in slots):
                    continue
                column = [0] * len(indices)
                for copy, word, value in nonzero:
                    result = list(target)
                    for j, letter in zip(slots, word):
                        result[j] = letter
                    column[indices[copy, tuple(result)]] = value
                columns.append(column)
    if not columns:
        return zeros(len(indices), 0)
    return hermite_normal_form(Matrix(columns).T)


def integer_kernel(matrix):
    diagonal, left, right = smith_normal_decomp(matrix, domain=ZZ)
    assert diagonal == left * matrix * right
    rank = sum(bool(diagonal[i, i]) for i in range(min(diagonal.shape)))
    return right[:, rank:]


def meet(left, right):
    if not left.cols or not right.cols:
        return zeros(left.rows, 0)
    kernel = integer_kernel(left.row_join(-right))
    return hermite_normal_form(left * kernel[:left.cols, :])


def initial_grade(lattice, degrees, degree):
    preceding = [j for j, d in enumerate(degrees) if d < degree]
    if preceding:
        lattice = lattice * integer_kernel(lattice[preceding, :])
    return hermite_normal_form(lattice[[j for j, d in enumerate(degrees) if d == degree], :])


def typed_membership():
    alphabets = {'num': ('0', '1'), 'cap': ('A', 'B')}
    seeds = (
        {(0, ('A', '1')): 4, (0, ('B', '0')): -2, (1, ('A', '0')): 1},
        {(0, ('0',)): -6},
        {(1, ('A',)): 5},
    )
    family = InsertionBasis(alphabets, seeds, copies=2, marked=('0', 'A'))
    rng = Random(71173)
    outcomes = [0, 0]
    for size in range(5):
        for shape in product(alphabets, repeat=size):
            expected = span(alphabets, shape, seeds, copies=2)
            assert expected == span(alphabets, shape, family.generators, copies=2)
            terms = tuple(product(range(2), words(alphabets, shape)))
            tests = [Matrix([rng.randint(-8, 8) for _ in terms]) for _ in range(6)]
            for _ in range(6):
                combination = Matrix(expected.cols, 1, lambda *_: rng.randint(-8, 8))
                tests.append(expected * combination)
            for column in tests:
                member = hermite_normal_form(expected.row_join(column)) == expected
                sparse = {term: int(value) for term, value in zip(terms, column) if value}
                assert family.contains(sparse) == member
                certificate = family.decompose(sparse)
                assert (certificate is not None) == member
                if member:
                    assert family.evaluate(certificate) == sparse
                outcomes[member] += 1
    empty = InsertionBasis(alphabets, [])
    unit = InsertionBasis(alphabets, [{(0, ()): -1}])
    assert empty.decompose({}) == ()
    assert not empty.contains({(0, ('A',)): 1})
    assert unit.contains({(0, ('0', 'A', '1')): -3})
    assert not family.contains({(1, ('1', 'A')): 1})
    try:
        family.contains({(0, ('A',)): 1, (0, ('1',)): 1})
    except ValueError:
        pass
    else:
        raise AssertionError('a vector mixing two shapes was accepted')
    print(f'All 31 typed shapes agree with direct Hermite normal form. Checked {outcomes[1]} members and {outcomes[0]} nonmembers.')


def gcd_and_overlaps():
    alphabets = {'slot': ('a', 'b')}
    seeds = ({(0, ('b',)): 4, (0, ('a',)): 1}, {(0, ('b',)): 2})
    family = InsertionBasis(alphabets, seeds)
    a, b = ('a',), ('b',)
    assert family.contains({(0, a): 1})
    assert not family.contains({(0, b): 1})
    unscaled_pair = {(0, a): 2}
    lattice = span(alphabets, ('slot',), (*seeds, unscaled_pair))
    assert lattice == span(alphabets, ('slot',), seeds)
    # At length one the extra unscaled relation supplies leading coefficient 2
    # at a. The only equal-leading-word pair then has its unscaled relation
    # reduced to zero, and a still cannot be cancelled in that shape.
    assert gcd(*(source[0, a] for source in (*seeds, unscaled_pair)
                 if max(source) == (0, a))) == 2
    assert lattice == Matrix([[1, 0], [0, 2]])

    large = 10**36 + 1
    coefficients = (6 * large, 10 * large, 15 * large)
    monomial = InsertionBasis(alphabets, ({(0, b): k} for k in coefficients))
    inserted = {(0, ('a', 'b', 'a')): -large}
    assert monomial.evaluate(monomial.decompose(inserted)) == inserted
    assert not monomial.contains({(0, b): large - 1})

    factors = [InsertionBasis(alphabets, [{(0, a): multiple}]) for multiple in (2, 3, 10)]
    intersection = factors[0].intersect(*factors[1:])
    assert intersection.contains({(0, ('b', 'a', 'b')): 30})
    assert not intersection.contains({(0, ('b', 'a', 'b')): 15})

    relation = [{(0, ('b', 'b')): 1, (0, ('a', 'a')): -1}]
    self_overlap = InsertionBasis(alphabets, relation)
    resulting = {(0, ('a', 'a', 'b')): 1, (0, ('b', 'a', 'a')): -1}
    assert self_overlap.contains(resulting) and len(self_overlap.generators) > 1
    for size in range(5):
        shape = ('slot',) * size
        assert span(alphabets, shape, relation) == span(alphabets, shape, self_overlap.generators)

    ternary = {'slot': ('a', 'b', 'c')}
    disjoint = [{(0, ('b',)): 2, (0, ('a',)): 1},
                {(0, ('c',)): 2, (0, ('a',)): 1}]
    disjoint_pair = InsertionBasis(ternary, disjoint)
    assert disjoint_pair.contains({(0, ('a', 'c')): 1, (0, ('b', 'a')): -1})
    assert any(max(row.values()) == 1 and len(next(iter(row))[1]) == 2
               for row in disjoint_pair.generators)
    print('Primitive pair cancellation supplies a at length one. The unscaled pair supplies only 2a as a leading term.')
    print('A three-coefficient Bézout certificate works beyond 36 digits. Both self-overlaps and disjoint overlaps produce essential new relations.')
    print('The integral intersection of the index 2, 3, and 10 ideals retains index 30.')


def three_mergers():
    alphabets = {'slot': ('a', 'b', 'c')}
    ab, bc, ac = [{u: 1, v: -1} for u, v in ('ab', 'bc', 'ac')]
    first, second, third = [InsertionBasis.at_least(alphabets, {'slot': [diff]}, 1)
                            for diff in (ab, bc, ac)]
    left = first.intersect(InsertionBasis.at_least(alphabets, {'slot': [bc, ac]}, 1))
    meets = (first.intersect(second), first.intersect(third), first.intersect(second, third))
    ab_word = {(0, (letter,)): value for letter, value in ab.items()}
    assert left.contains(ab_word)
    for single in meets[:2]:
        assert not single.contains(ab_word)
        assert not span(alphabets, ('slot',), single.generators).cols
    wedge = {(0, (u, v)): ab.get(u, 0) * bc.get(v, 0) - ab.get(v, 0) * bc.get(u, 0)
             for u, v in product(alphabets['slot'], repeat=2)}
    wedge = {term: value for term, value in wedge.items() if value}
    assert meets[2].contains(wedge)
    ranks = []
    for size in range(5):
        shape = ('slot',) * size
        a, b, c = [span(alphabets, shape, family.generators) for family in (first, second, third)]
        expected = (meet(a, b), meet(a, c), meet(meet(a, b), c))
        for lattice, computed in zip(expected, meets):
            assert lattice == span(alphabets, shape, computed.generators)
        ranks.append(expected[-1].cols)
    print('The three letter mergers violate distribution in shape length one.')
    print(f'The triple intersection contains a nonzero alternating tensor in length two. Smith ranks through length four are {ranks}.')

    # u=a-b, d=a-c and w=c form a basis. The first two difference lines
    # span a direct summand, so their depth-one intersection is generated
    # by u tensor (d-u) and its reverse with two distinct slots.
    adapted = {'slot': ('u', 'w', 'd')}
    u = {(0, ('u',)): 1}
    v = {(0, ('d',)): 1, (0, ('u',)): -1}
    two_lines = [{(0, ('u', 'd')): 1, (0, ('u', 'u')): -1},
                 {(0, ('d', 'u')): 1, (0, ('u', 'u')): -1}]
    marked_meet = InsertionBasis(adapted, two_lines, marked=('d',))
    for size in range(5):
        shape = ('slot',) * size
        assert span(adapted, shape, two_lines) == meet(span(adapted, shape, [u]),
                                                      span(adapted, shape, [v]))
    assert marked_meet.loss_bound() == 2
    print('The loss bound 2 in the adapted basis gives a uniform depth 3 for obtaining one disjoint slot for each of the three merger lines.')


def marked_grading():
    alphabets = {'slot': ('a', 'b')}
    relation = {(0, ('a', 'a')): 1, (0, ('b', 'b')): -1}
    family = InsertionBasis(alphabets, [relation], marked=('b',))
    graded = family.graded_generators()
    bound = family.loss_bound()
    assert bound >= 3
    verified = 0
    for size in range(bound + 3):
        shape = ('slot',) * size
        lattice = span(alphabets, shape, [relation])
        graded_span = span(alphabets, shape, graded)
        target_words = words(alphabets, shape)
        degrees = [word.count('b') for word in target_words]
        for degree in range(size + 1):
            expected = initial_grade(lattice, degrees, degree)
            actual = initial_grade(graded_span, degrees, degree)
            assert actual == expected
        for excess in range(1, size - bound + 1):
            low = [j for j, d in enumerate(degrees) if d < bound + excess]
            high = lattice * integer_kernel(lattice[low, :])
            for j in range(high.cols):
                value = vector(high[:, j], target_words)
                proof = family.decompose(value)
                assert proof and family.evaluate(proof) == value
                for placement in proof:
                    omitted = set(range(len(placement.anchor))) - set(placement.positions)
                    assert sum(placement.anchor[i] == 'b' for i in omitted) >= excess
                verified += 1
    assert verified
    print(f'The marked completion gives the uniform loss bound {bound}. Smith checks recover each first grade and certify {verified} positive-loss lifts.')


def main():
    gcd_and_overlaps()
    three_mergers()
    typed_membership()
    marked_grading()


if __name__ == '__main__':
    main()
