"""Independent checks of the ternary support, timing and cyclic span rules."""

from collections import Counter
from itertools import combinations, product
from math import prod

from check_ternary_sectors import FIELD, rank, root


def components(edges):
    todo = set(edges)
    while todo:
        group = {todo.pop()}
        while True:
            neighbors = {(x, y) for x, y in todo
                         if any(u == x or v == y for u, v in group)}
            if not neighbors:
                break
            group.update(neighbors)
            todo.difference_update(neighbors)
        yield frozenset(group)


def classify(edges):
    parts = list(components(edges))
    if len(parts) == 1:
        return "connected"
    if len(parts) == len(edges):
        return "matching"
    sizes = sorted(len(part) for part in parts)
    profiles = sorted((len({x for x, _ in part}), len({y for _, y in part}))
                      for part in parts)
    if sizes == [1, 2]:
        assert sorted(sorted(pair) for pair in profiles) == [[1, 1], [1, 2]]
        return "surjection"
    if sizes == [2, 2]:
        assert profiles == [(1, 2), (2, 1)]
        return "stars"
    assert sizes in ([1, 3], [1, 4]) and profiles == [(1, 1), (2, 2)]
    return "corner"


def support_checks():
    entries = tuple(product(range(3), repeat=2))
    totals = Counter()
    below = 0
    for k in range(1, 10):
        for support in combinations(entries, k):
            kind = classify(support)
            totals[kind] += 1
            if kind != "corner":
                continue
            one, two = sorted(components(support), key=len)
            a, b = next(iter(one))
            for i in range(1, k+1):
                for primary in map(frozenset, combinations(support, i)):
                    below += 1
                    if primary <= two or primary == one:
                        continue
                    left, right = tuple(zip(*primary))
                    if len(set(left)) == 2 or len(set(right)) == 2:
                        assert a in left and b in right
                    else:
                        assert classify(primary) in ("matching", "corner")
                        assert one <= primary
    assert sum(totals.values()) == 511
    count = varying = 0
    maps = list(product(range(2), repeat=2))
    for v in product(range(1, 5), repeat=4):
        table = {(i, j): v[2*i+j] for i, j in product(range(2), repeat=2)}
        if v[:2] == v[2:] or v[::2] == v[1::2]:
            continue
        kept = {(a, b) for a, b in product(maps, repeat=2)
                if all(table[a[i], b[j]] == w for (i, j), w in table.items())}
        assert kept in ({((0, 1), (0, 1))}, {((0, 1), (0, 1)), ((1, 0), (1, 0))})
        count += 1
        varying += len(kept) > 1
    print("Nonempty supports", dict(sorted(totals.items())), "corner subrelations", below)
    print(count, "distinct-row and distinct-column tables,", varying, "admit simultaneous swaps")


def shift_checks():
    # Each w has a plus at D=i and a minus at D=(i+1) mod r.
    # Eliminate n_w from the two equations, retaining the t_D.
    counts = Counter()
    for r in range(1, 5):
        for length in (4, 6, 8):
            for delta in (0, -1, 1):
                pairs = [v for v in product(range(length), repeat=r)
                         if all((v[i]+v[(i+1) % r]-delta) % length == 0 for i in range(r))]
                for anchors in product((None, 0, 1), repeat=r):
                    constrained = [v for v in pairs if all(
                        e is None or (v[i]-delta*e) % length == 0 for i, e in enumerate(anchors))]
                    initial = {e if not i % 2 else 1-e
                               for i, e in enumerate(anchors) if e is not None}
                    if r % 2:
                        expected = 0 if delta else (1 if initial else 2)
                        counts["negative circuit"] += 1
                    elif initial:
                        expected = int(not delta or len(initial) == 1)
                        counts["anchored"] += 1
                    else:
                        expected = length
                        counts["free"] += 1
                    assert len(constrained) == expected
                    if len(constrained) == 2 and r % 2:
                        assert all((y-x) % length == length//2
                                   for x, y in zip(*constrained))
    # The opposite side is possible on an odd period for a negative circuit.
    assert 2*3 % 5 == 1
    print("Signed time systems", dict(sorted(counts.items())), "odd period excluded")


def doubled(word, start, K, P):
    """Build both underlying position sequences and aggregate their products."""
    n = len(word)
    assert n % (2*P) == 0
    shifts = tuple(word[(i-start) % n] for i in range(n))
    # Repeat until both systems and the independent cyclic character close.
    plus, minus = [1], [1]
    for _ in range(FIELD-1):
        for left, right in zip(shifts[::2], shifts[1::2]):
            minus.append(minus[-1]*left % FIELD)
            plus.append(plus[-1]*right*K % FIELD)
        if plus[-1] == minus[-1] == pow(K, len(plus)-1, FIELD) == 1:
            break
    else:
        raise AssertionError("no return")
    # plus[t] is p_{D,-t}. Reverse the indexing to store p_{D,t}.
    N = len(plus)-1
    plus = [plus[-t % N] for t in range(N)]
    Q = []
    for t in range(N):
        x = pow(K, -t, FIELD)*plus[-t % N]
        Q.extend((x*minus[t] % FIELD, x*minus[t+1] % FIELD))
    for j, val in enumerate(Q):
        assert Q[(j+1) % (2*N)] == val*shifts[j % n] % FIELD
    return tuple(sum(Q[i::2*P]) % FIELD for i in range(2*P))


def span_checks():
    P = 4
    i = root(4)
    cases = sums = 0
    for K in (1, root(8), root(3)):
        for initial in (1, i):
            for mask in product(range(2), repeat=2*P):
                # Treat every parity separately via the two recurrences in doubled.
                base = [initial]+[1]*(2*P-1)
                variable = [j for j, free in enumerate(mask) if free]
                if variable and initial == 1:
                    base[variable[0]] = FIELD-1
                def is_correct(v):
                    return all(free or (v[(j+1) % (2*P)]-base[j]*v[j]) % FIELD == 0
                               for j, free in enumerate(mask))

                vectors = [doubled(tuple(base), 0, K, P)]
                for j in variable:
                    # A first period and an altered last multiplier at j.
                    start = (j+1) % (2*P)
                    first = tuple(base[start:]+base[:start])
                    second = (*first[:-1], (-first[-1]) % FIELD)
                    assert prod(first) % FIELD != prod(second) % FIELD
                    finish = first*3+second*3
                    vectors.append(doubled(first+second+finish, start, K, P))
                    vectors.append(doubled(second+first+finish, start, K, P))
                assert all(is_correct(v) for v in vectors)
                expected = len(variable) if variable else int(initial == 1)
                assert rank(vectors, 2*P) == expected
                cases += 1
                sums += len(vectors)
    print(cases, "patterns on doubled periods,", sums, "cyclic sums have the predicted span over F97")


if __name__ == "__main__":
    support_checks()
    shift_checks()
    span_checks()
