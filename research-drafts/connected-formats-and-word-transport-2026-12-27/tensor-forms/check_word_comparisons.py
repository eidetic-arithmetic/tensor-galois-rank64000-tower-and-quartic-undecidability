"""Exact end-to-end and adversarial checks for word_comparisons.py."""

from itertools import combinations, permutations, product
from random import Random

from word_comparisons import (
    Assignment, Comparison, Diagram, Image, Obstruction, Reading, Test,
    Variable, Witness, check_obstruction, check_witness, compose, evaluate,
    inverse, obstructs, solve,
)


def complete(iterator):
    while True:
        try:
            next(iterator)
        except StopIteration as result:
            return result.value


def k4():
    """The generating edge/vertex diagram of cancellation-words.tex."""
    edges = tuple(combinations(range(4), 2))
    child_letters = tuple(product(range(3), range(3), range(2)))
    exchange = tuple(child_letters.index((a, b, digit ^ int(a == b))) for a, b, digit in child_letters)
    variables = (Variable(3, 1),) * 4 + (Variable(len(child_letters), 1),) * 6
    comparisons = []
    for i, (u, v) in enumerate(edges, 4):
        comparisons.extend((
            Comparison(3, Image(i, tuple(a for a, _, _ in child_letters)), Image(u, (0, 1, 2))),
            Comparison(3, Image(i, tuple(b for _, b, _ in child_letters)), Image(v, (0, 1, 2))),
            Comparison(len(child_letters), Image(i, tuple(range(len(child_letters)))), Image(i, exchange)),
        ))
    diagram = Diagram(variables, tuple(comparisons))
    answer = solve(diagram)
    assert isinstance(answer, Witness) and check_witness(diagram, answer)
    assert not any(all(colors[u] != colors[v] for u, v in edges) for colors in product(range(3), repeat=4))
    assert max(map(len, answer.words)) == 3
    for i in range(4, 10):
        assert all(exchange[x] == x for x in answer.words[i])
    edge_lengths = tuple(map(len, answer.words[4:]))
    print(f"K4 conditional cancellation: ordinary fixed odd witness, edge lengths {edge_lengths}")
    print("  all 81 vertex assignments fail to provide fixed child letters on every edge")


def collapses_and_readings():
    identity, swap = (0, 1), (1, 0)
    degree_two = Assignment(2, (swap, identity, identity, identity, identity))
    degree_three = Assignment(3, ((1, 2, 0), (1, 0, 2), (0, 1, 2), (0, 1, 2), (0, 1, 2)))
    variable = Variable(5, 1)
    projection = Comparison(2, Image(0, (0, 0, 1, 0, 0)), Image(1, (0, 1)))
    prescription = Comparison(2, Image(1, (0, 1)), (1,))
    loop = Comparison(5, Image(0, (0, 1, 2, 3, 4)), Image(0, (0, 1, 2, 4, 3)))
    readings = (Reading(0, degree_two, swap), Reading(0, degree_three, evaluate((0, 1, 2), degree_three)))
    diagram = Diagram((variable, Variable(2, 1)), (projection, prescription, loop), readings)
    answer = solve(diagram)
    assert isinstance(answer, Witness) and check_witness(diagram, answer)
    assert len(answer.words[0]) == 3 and answer.words[1] == (1,)
    assert not check_witness(diagram, Witness(((2,), (1,))))
    print(f"constraints with a return, a prescribed word, new cancellation, and two finite readings: {answer.words}")


def cyclic_obstructions():
    flip = Comparison(2, Image(0, (0, 1)), Image(0, (1, 0)))
    diagram = Diagram((Variable(2, 1),), (flip,))
    answer = solve(diagram)
    assert isinstance(answer, Obstruction) and check_obstruction(diagram, answer)
    assert answer.tests and all(t.assignment.degree == 2 for t in answer.tests)
    assert not check_obstruction(diagram, Obstruction(()))
    assert check_obstruction(diagram, Obstruction((answer.tests[0],)))
    even = Diagram((Variable(2, 0),), (flip,))
    assert check_witness(even, solve(even))
    print("two-letter return swap: odd obstruction detected in C2, even identity succeeds")

    arrows = tuple(Image(0, tuple(int(i != j) for i in range(3))) for j in range(3))
    diagram = Diagram((Variable(3, 1),), tuple(Comparison(2, arrows[0], f) for f in arrows[1:]))
    answer = solve(diagram)
    assert isinstance(answer, Obstruction) and check_obstruction(diagram, answer)
    assert all(t.assignment.degree == 3 for t in answer.tests)
    small = tuple(Test(i, Assignment(2, images))
                  for i in range(2) for images in product(permutations(range(2)), repeat=2))
    assert not check_obstruction(diagram, Obstruction(small))
    three_cycle = Assignment(3, ((1, 2, 0), (0, 1, 2)))
    compact = Obstruction(tuple(Test(i, three_cycle) for i in range(2)))
    assert check_obstruction(diagram, compact)
    print(f"three-color projections: all C2 tests pass; found obstruction at S3 ({len(answer.tests)} tests)")
    print("  two explicit C3 tests already suffice")


def nonabelian_reading():
    one, r, s = tuple(range(4)), (1, 2, 3, 0), (0, 3, 2, 1)
    assert compose(s, compose(r, s)) == inverse(r)
    assignment = Assignment(4, (r, s, one))
    commutator = (0, 2, 1, 2, 2, 0, 2, 1)
    wanted = compose(r, r)
    assert wanted != one and evaluate(commutator, assignment) == wanted
    diagram = Diagram((Variable(3, 0),), (Comparison(3, Image(0, (0, 1, 2)), ()),),
                      (Reading(0, assignment, wanted),))
    assert not check_obstruction(diagram, Obstruction(()))
    abelian = []
    for images in product(permutations(range(3)), repeat=3):
        if all(compose(a, b) == compose(b, a) for a, b in combinations(images, 2)):
            abelian.append(Test(0, Assignment(3, images)))
    assert all(evaluate(commutator, test.assignment) == (0, 1, 2) for test in abelian)
    assert not check_obstruction(diagram, Obstruction(tuple(abelian)))
    answer = solve(diagram, early_tests=(Test(0, assignment),))
    assert isinstance(answer, Obstruction) and check_obstruction(diagram, answer)
    assert len(answer.tests) == 1
    print(f"D8 reading: {len(abelian)} abelian S3 assignments admit the commutator; one D8 test certifies impossibility")


def randomized_finite_checks():
    rng = Random(720)
    group = tuple(permutations(range(3)))
    positive = 0
    negative = 0
    for _ in range(64):
        variables = tuple(Variable(rng.randrange(3), rng.randrange(2)) for _ in range(3))
        comparisons = []
        for _ in range(3):
            ends = []
            for _ in range(2):
                i = rng.randrange(3)
                if rng.randrange(4) == 0:
                    ends.append(tuple(rng.choices(range(2), k=rng.randrange(3))))
                else:
                    ends.append(Image(i, tuple(rng.choices(range(2), k=variables[i].size))))
            comparisons.append(Comparison(2, *ends))
        diagram = Diagram(variables, tuple(comparisons))
        certificate = Obstruction(tuple(Test(i, Assignment(3, tuple(rng.choices(group, k=2)))) for i in range(3)))
        failed = complete(obstructs(diagram, certificate.tests))
        assert failed == check_obstruction(diagram, certificate)
        if failed:
            negative += 1
        else:
            positive += 1
    assert positive and negative
    print(f"64 seeded finite CSP replays agree with the independent checker: {positive} pass, {negative} fail")


def edge_cases():
    empty = Diagram((), ())
    assert check_witness(empty, solve(empty))
    no_letter = Diagram((Variable(0, 1),), ())
    assert check_obstruction(no_letter, solve(no_letter))
    fixed_literals = Diagram((), (Comparison(1, (), (0,)),))
    assert check_obstruction(fixed_literals, solve(fixed_literals))
    impossible_pair = Diagram((Variable(1, 1), Variable(1, 0)),
                              (Comparison(1, Image(0, (0,)), Image(1, (0,))),))
    assert check_obstruction(impossible_pair, solve(impossible_pair))
    print("empty products, empty alphabets, constant-only constraints and parity mismatch checked")


if __name__ == "__main__":
    k4()
    collapses_and_readings()
    cyclic_obstructions()
    nonabelian_reading()
    randomized_finite_checks()
    edge_cases()
