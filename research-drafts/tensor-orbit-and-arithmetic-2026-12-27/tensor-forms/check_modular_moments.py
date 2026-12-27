from itertools import permutations, product

from modular_moments import Graph, Model, fiber_labels


def independent_sum(model, graph):
    value = 0
    for images in product(*(range(model.sizes[t]) for t in graph.types)):
        term = 1
        for i, j, k in graph.edges:
            label = (graph.types[i], graph.types[j], k)
            term = term * model.matrices[label][images[i]][images[j]] % model.p
        value = (value + term) % model.p
    return value


def edge(kind="x"):
    return Graph(("A", "B"), ((0, 1, kind),))


def bipartite_graphs(max_left, max_right, multiplicity):
    for a in range(1, max_left + 1):
        for b in range(1, max_right + 1):
            pairs = tuple(product(range(a), range(a, a + b)))
            for counts in product(range(multiplicity + 1), repeat=len(pairs)):
                edges = tuple((i, j, "x") for (i, j), k in zip(pairs, counts) for _ in range(k))
                if len({x for i, j, _ in edges for x in (i, j)}) == a + b:
                    yield Graph(("A",) * a + ("B",) * b, edges)


def check_order(action, p):
    moved = False
    for permutation in action.values():
        for i, image in enumerate(permutation):
            moved |= image != i
            for _ in range(p - 1):
                image = permutation[image]
            assert image == i
    assert moved


def brute_p_automorphism(model):
    types = tuple(model.sizes)
    for actions in product(*(permutations(range(model.sizes[t])) for t in types)):
        action = dict(zip(types, actions))
        if not model.automorphism(action):
            continue
        any_moved = False
        valid = True
        for row in actions:
            for i, target in enumerate(row):
                any_moved |= i != target
                for _ in range(model.p - 1):
                    target = row[target]
                valid &= i == target
        if valid and any_moved:
            return action
    return None


def verify_reduction(model, tests, *, brute=False):
    reduction = model.decide()
    powered = model.kronecker(model.p - 1)
    current = powered.pad()
    for graph in tests:
        assert {i for a, b, _ in graph.edges for i in (a, b)} == set(range(len(graph.types)))
        direct = independent_sum(model, graph)
        assert model.evaluate(graph) == direct
        assert independent_sum(powered, graph) == pow(direct, model.p - 1, model.p)
        assert independent_sum(current, graph) == int(bool(direct))
    expected = [dict(current.sizes)]
    for action in reduction.automorphisms:
        assert current.automorphism(action)
        check_order(action, model.p)
        fixed = {t: tuple(i for i, j in enumerate(row) if i == j) for t, row in action.items()}
        after = current.restrict(fixed)
        assert all(n % model.p == 1 for n in after.sizes.values())
        for graph in tests:
            assert independent_sum(current, graph) == independent_sum(after, graph)
        current = after
        expected.append(dict(current.sizes))
    assert tuple(expected) == reduction.sizes
    assert current.matrices == reduction.model.matrices
    assert current.p_automorphism() is None
    if brute:
        assert brute_p_automorphism(current) is None
    return reduction


def exhaustive_small():
    for p in (2, 3):
        graphs = tuple(bipartite_graphs(2, 2, p - 1))
        passing = 0
        for a, b, c, d in product(range(p), repeat=4):
            model = Model(p, {"A": 2, "B": 2}, {("A", "B", "x"): ((a, b), (c, d))})
            assert (model.p_automorphism() is None) == (brute_p_automorphism(model) is None)
            found_zero = any(independent_sum(model, h) == 0 for h in graphs)
            verdict = model.decide().universal
            assert verdict == (not found_zero), (p, (a, b, c, d), verdict)
            passing += verdict
        print(f"F{p}: all {p ** 4} two-by-two matrices match direct enumeration; {passing} pass")


def paired_automorphism():
    for p, n in ((2, 3), (3, 4)):
        matrix = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
        model = Model(p, {"A": n, "B": n}, {("A", "B", "x"): matrix})
        assert len(set(matrix)) == n
        tests = (edge(), Graph(("A", "B", "A"), ((0, 1, "x"), (2, 1, "x"))))
        result = verify_reduction(model, tests, brute=True)
        assert result.universal
        assert result.sizes[0] == {"A": n ** (p - 1), "B": n ** (p - 1)}
        assert result.sizes[-1] == {"A": 1, "B": 1}
        assert all(sizes["A"] == sizes["B"] for sizes in result.sizes)
        assert all(action["A"] == action["B"] for action in result.automorphisms)
        print(f"F{p}: {n} matching components pass via simultaneous order-{p} reductions without twins")


def isolates_and_power():
    isolates = Model(2, {"A": 2, "B": 2}, {("A", "B", "x"): ((1, 0), (0, 0))})
    single = Graph(("A",))
    assert isolates.evaluate(single) == 0 and isolates.pad().evaluate(single) == 1
    result = verify_reduction(isolates, (edge(),), brute=True)
    assert result.universal
    assert result.sizes == ({"A": 3, "B": 3}, {"A": 1, "B": 3}, {"A": 1, "B": 1})
    print("a one-edge support passes despite its zero isolated-vertex sum before padding")

    negative = Model(3, {"A": 1, "B": 1}, {("A", "B", "x"): ((-1,),)})
    assert negative.p_automorphism() is None and negative.evaluate(edge()) == 2
    assert not negative.is_unit()
    assert verify_reduction(negative, (edge(),), brute=True).universal
    print("a rigid negative edge passes only after the Kronecker square")

    twins = Model(3, {"A": 2, "B": 1}, {("A", "B", "x"): ((1,), (1,))})
    assert twins.automorphism({"A": (1, 0), "B": (0,)}) and twins.p_automorphism() is None
    assert twins.evaluate(edge()) == 2
    assert twins.restrict({"A": (), "B": (0,)}).evaluate(edge()) == 0
    print("an order-two fixed-set replacement in characteristic three changes the sum")


def different_labels_and_directions():
    first = Model(2, {"A": 2, "B": 2}, {("A", "B", "x"): ((1, 0), (0, 0))})
    second = Model(2, {"A": 2, "B": 2}, {("B", "A", "y"): ((0, 0), (0, 1))})
    assert first.decide().universal and second.decide().universal
    combined = Model(2, first.sizes, first.matrices | second.matrices)
    mixed = Graph(("A", "B"), ((0, 1, "x"), (1, 0, "y")))
    assert independent_sum(combined, mixed) == 0
    assert not verify_reduction(combined, (edge(), mixed), brute=True).universal
    print("two individually valid directed labels fail when their occurrences are combined")


def signed_fiber():
    # One K_1,2 contains both signs in the same connected component and
    # tag, and three K_1,1 components contribute zero to connected sums.
    allowed = {(0, 0): 1, (0, 1): -1, (1, 2): 1, (2, 3): 1, (3, 4): 1}
    scopes = {("A", "B", "tied"): allowed}
    separate = fiber_labels(3, {"A": 4, "B": 5}, scopes, exponents=(0,))
    signed = fiber_labels(3, {"A": 4, "B": 5}, scopes)
    zero, one = edge(("tied", 0)), edge(("tied", 1))
    parallel = Graph(("A", "B"), ((0, 1, ("tied", 1)),) * 2)
    assert independent_sum(signed, zero) == 2
    assert independent_sum(signed, one) == 0
    assert independent_sum(signed, parallel) == 2
    assert verify_reduction(separate, (zero,)).universal
    assert not verify_reduction(signed, (zero, one, parallel)).universal
    assert signed.matrices["A", "B", ("tied", 0)][0][2] == 0
    print("signed disconnected tied fiber: support-only passes; one signed edge sums to 0, two to 2")


def main():
    exhaustive_small()
    paired_automorphism()
    isolates_and_power()
    different_labels_and_directions()
    signed_fiber()


if __name__ == "__main__":
    main()
